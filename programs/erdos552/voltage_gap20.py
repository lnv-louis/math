from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path

from pysat.solvers import Solver

from gap20 import stats
from repair185 import adjacent
from voltage185 import encode, forest, lift, no_four_cycles


def parity_solution(n, edges):
    adj = adjacent(n, edges)
    ids = {edge: i+1 for i, edge in enumerate(sorted(edges))}
    rows = {}
    for u, v in combinations(range(n), 2):
        for a, b in combinations(adj[u] & adj[v], 2):
            row = 1
            for edge in ((u,a), (v,a), (u,b), (v,b)):
                row ^= 1 << ids[tuple(sorted(edge))]
            while row > 1:
                k = row.bit_length()-1
                if k not in rows:
                    rows[k] = row
                    break
                row ^= rows[k]
            if row == 1:
                return None
    sol = 1
    for k, row in sorted(rows.items()):
        sol |= ((row & sol).bit_count() % 2) << k
    return {edge: (sol >> i) & 1 for edge, i in ids.items()}


def check_quotient(path, n, sheets):
    edges = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    assert len(set(edges)) == len(edges) and all(0 <= u < v < n for u,v in edges)
    adj = adjacent(n, edges)
    degree = min(map(len, adj))
    codegrees = [len(a & b) for a,b in combinations(adj, 2)]
    triangles = {sum(len(row & adj[v]) for v in row)//2 for row in adj}
    cap = max(codegrees)
    penalty = sum(max(0, c-sheets)**2 for c in codegrees)
    print(f"{path.name}: minimum degree {degree}, maximum codegree {cap}, "
          f"triangle counts {len(triangles)}, excess score {penalty}.", flush=True)
    return set(edges) if degree >= 19 and cap <= sheets else None


def saturation_screen(n, edges, sheets):
    adj = adjacent(n, edges)
    free = {edge: i for i, edge in enumerate(sorted(edges-set(forest(adj))))}
    rows = {}
    all_paths = []

    def accumulate(row, term, multiplier):
        for i, x in term.items():
            v = (row.get(i, 0)+multiplier*x) % 3
            if v:
                row[i] = v
            else:
                row.pop(i, None)

    def reduce(row):
        for i, other in sorted(rows.items()):
            if i in row:
                accumulate(row, other, -row[i])

    def path(u, w, v):
        return {free[edge]: 1 if a < b else 2 for a,b in ((u,w),(w,v))
                if (edge := tuple(sorted((a,b)))) in free}

    for u,v in combinations(range(n), 2):
        middle = adj[u] & adj[v]
        if len(middle) <= 1:
            continue
        choices = [path(u,w,v) for w in sorted(middle)]
        all_paths.append((u,v,choices))
        if len(middle) == sheets:
            total = {}
            for term in choices:
                accumulate(total, term, 1)
            reduce(total)
            if total:
                i = min(total)
                rows[i] = {j: x*total[i]%3 for j,x in total.items()}
    obstruction = None
    for u,v,choices in all_paths:
        frequencies = {}
        for term in choices:
            reduce(term)
            key = frozenset(term.items())
            frequencies[key] = frequencies.get(key, 0)+1
            if frequencies[key] > sheets//3:
                obstruction = u,v
                break
        if obstruction:
            break
    return len(rows), len(free), obstruction


def solve(n, edges, sheets, budget):
    if sheets == 2:
        label = parity_solution(n, edges)
        return label is not None, label, 0
    clauses, values = encode(n, edges, sheets)
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        solver.conf_budget(budget)
        ok = solver.solve_limited()
        labels = None
        if ok:
            model = set(solver.get_model())
            labels = {edge: next(i for i, var in enumerate(row) if var in model)
                      for edge, row in values.items()}
        return ok, labels, solver.accum_stats()["conflicts"]


def verify():
    n, count = 5, 0
    universe = list(combinations(range(n), 2))
    for seed in (10, 31, 127, 376, 777, 1023):
        edges = {e for i, e in enumerate(universe) if (seed >> i) & 1}
        for sheets in (2, 3):
            expected = any(no_four_cycles(n*sheets, lift(dict(zip(edges, label)), sheets))
                           for label in product(range(sheets), repeat=len(edges)))
            result, label, _ = solve(n, edges, sheets, 10000)
            assert result is expected
            assert not result or no_four_cycles(n*sheets, lift(label, sheets))
            if sheets == 3 and expected:
                assert saturation_screen(n, edges, sheets)[2] is None
            count += 1
    print(f"{count} two- and three-sheet voltage decisions agree with direct exhaustive lifts.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("path", type=Path, nargs="*")
    parser.add_argument("--budget", type=int, default=150000)
    parser.add_argument("--screen-only", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.verify:
        verify()
    for path in args.path:
        _, v, f, _ = path.stem.split("-")
        n, sheets = int(v), int(f)
        edges = check_quotient(path, n, sheets)
        if not edges:
            continue
        if sheets in (3, 9):
            rank, columns, blocked = saturation_screen(n, edges, sheets)
            print(f"{path.name}: mod-3 saturation rank {rank}/{columns}, "
                  f"forced overfull residue {blocked}.", flush=True)
            if blocked:
                continue
        if args.screen_only:
            continue
        result, label, conflicts = solve(n, edges, sheets, args.budget)
        print(f"{path.name}: voltage {result}, {conflicts} conflicts.", flush=True)
        if result:
            output = path.with_name(f"{n*sheets}-voltage-{path.stem}.edges")
            output.write_text("".join(f"{u} {v}\n" for u, v in sorted(lift(label, sheets))))
            assert stats(output, n*sheets, sheets, True)[0] >= 19
