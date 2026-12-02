import argparse
import json
from collections import Counter
from itertools import combinations, product
from math import isqrt
from pathlib import Path

from pynauty import Graph, autgrp
from pysat.card import CardEnc
from pysat.formula import CNF
from pysat.solvers import Cadical195

from exact_min_degree import verify


def field_table(q):
    if q in (4, 8, 9, 16):
        p, degree, constant, linear = {4: (2, 2, 1, 1),
                                       8: (2, 3, 1, 1),
                                       9: (3, 2, 1, 0),
                                       16: (2, 4, 1, 1)}[q]
    else:
        return lambda a, b: (a+b) % q, lambda a, b: a*b % q

    def digits(a):
        return [a//p**i % p for i in range(degree)]

    def add(a, b):
        return sum((u+v) % p * p**i
                   for i, (u, v) in enumerate(zip(digits(a), digits(b))))

    def mul(a, b):
        c = [0]*(2*degree-1)
        for i, u in enumerate(digits(a)):
            for j, v in enumerate(digits(b)):
                c[i+j] += u*v
        for i in range(len(c)-1, degree-1, -1):
            c[i-degree] -= constant*c[i]
            c[i-degree+1] -= linear*c[i]
        return sum(c[i] % p * p**i for i in range(degree))

    table = [[mul(a, b) for b in range(q)] for a in range(q)]
    assert all(set(row) == set(range(q)) for row in table[1:])
    return add, lambda a, b: table[a][b]


def classical(q, unitary=False):
    add, mul = field_table(q)
    points = [(1, x, y) for x, y in product(range(q), repeat=2)]
    points += [(0, 1, x) for x in range(q)] + [(0, 0, 1)]
    rows = []
    for x, y, z in points:
        if unitary:
            assert q in (4, 9)
            x, y, z = [mul(a, a) if q == 4 else mul(mul(a, a), a) for a in (x, y, z)]
        rows.append({i for i, (a, b, c) in enumerate(points)
                     if add(add(mul(x, c), mul(y, b)), mul(z, a)) == 0})
    return rows


def compose(a, b):
    return tuple(a[i] for i in b)


def nonclassical(path):
    lines = [set(map(int, line.split())) for line in path.read_text().splitlines()]
    v = 91
    assert len(lines) == v and all(len(row) == 10 and row <= set(range(v))
                                   for row in lines)
    assert all(len(a & b) == 1 for a, b in combinations(lines, 2))
    adj = {i: {v+j for j in row} for i, row in enumerate(lines)}
    adj.update({v+j: {i for i, row in enumerate(lines) if j in row}
                for j in range(v)})
    generators, size, exponent, _, _ = autgrp(Graph(2*v, adjacency_dict=adj))
    generators = [tuple(g) for g in generators]
    if not any(g[0] >= v for g in generators):
        print(f"{path.stem}: no side-swapping incidence automorphism", flush=True)
        return {}

    group = [tuple(range(2*v))]
    seen = set(group)
    for g in group:
        for s in generators:
            sg = compose(s, g)
            if sg not in seen:
                seen.add(sg)
                group.append(sg)
    assert len(group) == size*10**exponent
    polarities = {g for g in group if g[0] >= v and all(g[g[i]] == i for i in range(v))}
    count = len(polarities)
    inverse = [tuple(g.index(i) for i in range(2*v)) for g in generators]
    classes = []
    while polarities:
        rep = min(polarities)
        orbit = [rep]
        polarities.remove(rep)
        for g in orbit:
            for s, si in zip(generators, inverse):
                conjugate = compose(s, compose(g, si))
                if conjugate in polarities:
                    polarities.remove(conjugate)
                    orbit.append(conjugate)
        rows = [{j for j in range(v) if rep[j]-v in lines[i]} for i in range(v)]
        classes.append((sum(i in row for i, row in enumerate(rows)), rows))
    print(f"{path.stem}: {count} polarities; class absolute counts "
          f"{sorted(a for a, _ in classes)}", flush=True)
    return {f"{path.stem}-{a}-{i}": rows
            for i, (a, rows) in enumerate(sorted(classes, key=lambda item: item[0]), 1)}


def moment_bounds(q, n, d):
    v = q*q+q+1
    parity = n*d % 2
    total = (q+1)*n
    squares = q*n+n*n

    def balanced_squares(k, total):
        if not 0 <= total <= (q+1)*k:
            return float("inf")
        if k == 0:
            return 0
        a, b = divmod(total, k)
        return k*a*a + b*(2*a+1)

    sums = [s for s in range(n*d+parity, total+1)
            if balanced_squares(n, s)+balanced_squares(v-n, total-s) <= squares]
    if not sums:
        return -1, 0, q+1
    outside = ([a for a in range(q+2)
                if any(balanced_squares(n, s)+a*a+
                       balanced_squares(v-n-1, total-s-a) <= squares for s in sums)]
               if v > n else [0, q+1])
    return sums[-1]-n*d, min(outside), max(outside)


def induced(rows, n, d, budget):
    v = len(rows)
    q = isqrt(v)
    slack, outside_min, outside_max = moment_bounds(q, n, d)
    if slack < 0:
        return []
    parent = [row-{i} for i, row in enumerate(rows)]
    cnf = CNF()
    cnf.nv = 2*v
    cnf.extend(CardEnc.equals(list(range(1, v+1)), bound=n, top_id=cnf.nv).clauses)
    absolute = [i for i, row in enumerate(rows, 1) if i-1 in row]
    cnf.extend(CardEnc.atmost(absolute, bound=slack-(n*d)%2, top_id=cnf.nv).clauses)
    exceptions = list(range(v+1, 2*v+1))
    single_exception = slack == n*d % 2 == 1
    card = CardEnc.equals if single_exception else CardEnc.atmost
    cnf.extend(card(exceptions, bound=slack, top_id=cnf.nv).clauses)
    for i, row in enumerate(parent, 1):
        lits = sorted(j+1 for j in row)
        clauses = CardEnc.atleast(lits, bound=d, top_id=cnf.nv).clauses
        cnf.extend([[-i, *clause] for clause in clauses])
        clauses = CardEnc.atmost(lits, bound=d-(i-1 in rows[i-1]),
                                  top_id=cnf.nv).clauses
        cnf.extend([[-i, i+v, *clause] for clause in clauses])
        if single_exception:
            cnf.append([-i-v, i])
            clauses = CardEnc.atleast(lits, bound=d+1, top_id=cnf.nv).clauses
            cnf.extend([[-i-v, *clause] for clause in clauses])
        if 0 < outside_min <= len(lits):
            clauses = CardEnc.atleast(lits, bound=outside_min, top_id=cnf.nv).clauses
            cnf.extend([[i, *clause] for clause in clauses])
        clauses = CardEnc.atmost(lits, bound=outside_max, top_id=cnf.nv).clauses
        cnf.extend([[i, *clause] for clause in clauses])
    coloring = [{i-1 for i in absolute}, set(range(v))-{i-1 for i in absolute}]
    _, _, _, orbit, _ = autgrp(Graph(v, adjacency_dict=dict(enumerate(parent)),
                                    vertex_coloring=coloring))
    parts = {}
    for i, o in enumerate(orbit, 1):
        parts.setdefault(o, []).append(i)
    excluded = []
    unknown = False
    shift = v if single_exception else 0
    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        for part in parts.values():
            if single_exception and part[0] in absolute:
                continue
            solver.conf_budget(budget)
            answer = solver.solve_limited(assumptions=[part[0]+shift, *excluded])
            if answer is True:
                keep = [i-1 for i in solver.get_model() if 0 < i <= v]
                assert len(keep) == n
                verify(n, d, [(i, j) for i, j in combinations(range(n), 2)
                              if keep[j] in parent[keep[i]]])
                return keep
            unknown |= answer is None
            excluded.extend(-i-shift for i in part)
    return None if unknown else []


def embedding(rows, n, d, edges):
    v = len(rows)
    if 2*len(edges)-n*d > moment_bounds(isqrt(v), n, d)[0]:
        return []
    parent = [row-{i} for i, row in enumerate(rows)]
    masks = [sum(1 << j for j in row) for row in parent]
    all_vertices = (1 << v)-1
    wanted = [set() for _ in range(n)]
    for i, j in edges:
        wanted[i].add(j)
        wanted[j].add(i)
    initial = {i: sum(1 << j for j in range(v) if len(parent[j]) >= len(wanted[i]))
               for i in range(n)}
    image = [-1]*n

    def search(domains):
        if not domains:
            return image.copy()
        i = min(domains, key=lambda x: (domains[x].bit_count(), -len(wanted[x])))
        choices = domains[i]
        while choices:
            bit = choices & -choices
            choices ^= bit
            j = bit.bit_length()-1
            linked = masks[j]
            unlinked = all_vertices ^ (linked | bit)
            remaining = {k: options & (linked if k in wanted[i] else unlinked)
                         for k, options in domains.items() if i != k}
            if all(remaining.values()):
                image[i] = j
                result = search(remaining)
                if result:
                    return result
        return []

    result = search(initial)
    if result:
        assert len(set(result)) == n
        assert all((j in wanted[i]) == (result[j] in parent[result[i]])
                   for i, j in combinations(range(n), 2))
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("hughes", type=Path)
    parser.add_argument("hall", type=Path)
    parser.add_argument("--budget", type=int, default=200000)
    parser.add_argument("--witnesses", type=Path)
    parser.add_argument("--embeddings", action="store_true")
    args = parser.parse_args()
    parents = {f"PG{q}-orthogonal": classical(q) for q in (3, 4, 5, 7, 8, 9)}
    for q in (4, 9):
        parents[f"PG{q}-unitary"] = classical(q, unitary=True)
    parents.update(nonclassical(args.hall))
    parents.update(nonclassical(args.hughes))
    targets = {11: 3, 16: 4, 27: 5, 29: 5}
    if args.embeddings:
        originals = json.loads(Path(__file__).with_name("min-degree-sat-witnesses.json")
                               .read_text())
    witnesses = {}
    print("parent,absolute,N,h,status", flush=True)
    for name, rows in parents.items():
        q = isqrt(len(rows))
        assert all(len(a & b) == 1 for a, b in combinations(rows, 2))
        assert all(len(row) == q+1 and all(i in rows[j] for j in row)
                   for i, row in enumerate(rows))
        absolute = sum(i in row for i, row in enumerate(rows))
        for n, d in targets.items():
            if n > len(rows):
                continue
            keep = (embedding(rows, n, d, originals[str(n)]) if args.embeddings
                    else induced(rows, n, d, args.budget))
            status = "SAT" if keep else "budget" if keep is None else "UNSAT"
            if keep:
                witnesses.setdefault(name, {})[n] = keep
            print(f"{name},{absolute},{n},{d},{status}", flush=True)
    if args.witnesses:
        args.witnesses.write_text(json.dumps(witnesses, separators=(",", ":"))+"\n")


if __name__ == "__main__":
    main()
