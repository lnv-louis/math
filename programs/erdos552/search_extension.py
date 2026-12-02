import argparse
from itertools import combinations
from pathlib import Path
from random import Random
from time import monotonic

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool

from search_graph import solve, verified


def polarity_from_plane(rows, absolute_count):
    order = len(rows)
    join = {}
    meet = {}
    for i, row in enumerate(rows):
        for a, b in combinations(sorted(row), 2):
            assert (a, b) not in join
            join[a, b] = join[b, a] = i
    columns = [{i for i, row in enumerate(rows) if p in row} for p in range(order)]
    for i, column in enumerate(columns):
        for a, b in combinations(sorted(column), 2):
            assert (a, b) not in meet
            meet[a, b] = meet[b, a] = i
    assert len(meet) == len(join) == order * (order - 1)

    def complete(mapping, unused, fixed):
        if not unused:
            return mapping if fixed == absolute_count else None
        p = next(p for p in range(order) if p not in mapping)
        for line in sorted(unused):
            new, free, count = mapping.copy(), unused.copy(), fixed
            pending = [(p, line)]
            while pending:
                a, x = pending.pop()
                if a in new:
                    if new[a] != x:
                        break
                    continue
                if x not in free or any((a in rows[y]) != (b in rows[x]) for b, y in new.items()):
                    break
                count += a in rows[x]
                if count > absolute_count or count + len(free) - 1 < absolute_count:
                    break
                pending.extend((meet[x, y], join[a, b]) for b, y in new.items())
                new[a] = x
                free.remove(x)
            else:
                answer = complete(new, free, count)
                if answer is not None:
                    return answer
        return None

    mapping = complete({}, set(range(order)), 0)
    if mapping is None:
        raise ValueError('no polarity with the requested absolute count')
    return [(a, b) for a, b in combinations(range(order), 2) if b in rows[mapping[a]]]


def extension(order, degree, core_size, core_edges):
    variables = IDPool()
    cnf = CNF()
    rows = [dict() for _ in range(order)]
    free = {}
    for a, b in combinations(range(order), 2):
        if b >= core_size:
            free[a, b] = value = variables.id()
        elif (a, b) in core_edges:
            value = True
        else:
            continue
        rows[a][b] = rows[b][a] = value

    for row in rows:
        deficit = degree - sum(value is True for value in row.values())
        if deficit > 0:
            options = [value for value in row.values() if value is not True]
            if deficit > len(options):
                cnf.append([])
            else:
                cnf.extend(CardEnc.atleast(options, deficit, vpool=variables,
                                            encoding=EncType.seqcounter).clauses)

    wedges = {}
    for row in rows:
        for (a, x), (b, y) in combinations(sorted(row.items()), 2):
            wedges.setdefault((a, b), []).append((x, y))
    for pairs in wedges.values():
        fixed = sum(x is True and y is True for x, y in pairs)
        if fixed > 1:
            cnf.append([])
        elif fixed:
            cnf.extend([-v for v in pair if v is not True] for pair in pairs
                       if any(v is not True for v in pair))
        elif len(pairs) > 1:
            centers = []
            for x, y in pairs:
                if x is True or y is True:
                    centers.append(y if x is True else x)
                else:
                    z = variables.id()
                    cnf.append([-x, -y, z])
                    centers.append(z)
            cnf.extend(CardEnc.atmost(centers, 1, vpool=variables,
                                       encoding=EncType.seqcounter).clauses)

    def extract(model):
        return sorted([*core_edges, *(e for e, var in free.items() if var in model)])

    return cnf, extract


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('plane', type=Path, help='Moorhouse point-line incidence text')
    parser.add_argument('--absolutes', type=int, required=True)
    parser.add_argument('--remove', type=int, nargs='+', default=[4, 8, 12])
    parser.add_argument('--attempts', type=int, default=20)
    parser.add_argument('--seconds', type=float, default=60, help='maximum solve time per core')
    parser.add_argument('--seed', type=int, default=0)
    args = parser.parse_args()
    plane = args.plane.read_text().splitlines()
    rows = [set(map(int, line.split())) for line in plane if line.strip()]
    q = len(rows[0]) - 1
    order = q * q + q + 1
    if len(rows) != order or any(len(row) != q + 1 for row in rows):
        parser.error('invalid projective-plane dimensions')
    if any(not 0 <= r < order for r in args.remove) or args.attempts <= 0 or args.seconds <= 0:
        parser.error('invalid search limits')
    base = polarity_from_plane(rows, args.absolutes)
    verified(order, q, base)
    print(f'Polarity: order {order}, {args.absolutes} absolute points, {len(base)} edges', flush=True)
    rng = Random(args.seed)
    counts = dict(SAT=0, UNSAT=0, TIMEOUT=0)
    for i in range(args.attempts):
        r = args.remove[i % len(args.remove)]
        pool = list(range(order)) if i % 2 == 0 else sorted(rng.choice(rows))
        removed = rng.sample(pool, min(r, len(pool)))
        removed.extend(rng.sample(sorted(set(range(order)) - set(removed)), r - len(removed)))
        relabel = {v: j for j, v in enumerate(v for v in range(order) if v not in removed)}
        core = {(relabel[a], relabel[b]) for a, b in base if a in relabel and b in relabel}
        start = monotonic()
        cnf, extract = extension(order + 1, q, len(relabel), core)
        result, model = solve(cnf, args.seconds, 'g4')
        label = 'SAT' if result else 'TIMEOUT' if result is None else 'UNSAT'
        counts[label] += 1
        print(f'{label}: removed={sorted(removed)}, {cnf.nv} variables, {len(cnf.clauses)} clauses, '
              f'{monotonic() - start:.1f}s', flush=True)
        if result:
            edges = extract(model)
            verified(order + 1, q, edges)
            print(f'Verified witness: order={order + 1}, minimum degree at least {q}; edges={edges}', flush=True)
            break
    print(f'Restricted search: {counts}', flush=True)


if __name__ == '__main__':
    main()
