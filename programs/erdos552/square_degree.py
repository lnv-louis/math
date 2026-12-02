import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical195

from exact_min_degree import root_partitions, verify
from extend_min_degree import DELETED_AT_100, induced_edges
from polarity_parents import classical, moment_bounds


DELETED_AT_144 = {
    2, 3, 10, 15, 19, 23, 32, 37, 47, 48, 55, 58, 59, 62, 63, 64, 68, 72,
    75, 79, 81, 86, 98, 100, 101, 113, 114, 117, 121, 127, 131, 132, 140,
    148, 153, 154, 164, 167, 178,
}


def check(order, degree, edges):
    verify(order, degree, edges)
    near = [set() for _ in range(order)]
    for a, b in edges:
        near[a].add(b)
        near[b].add(a)
    degrees = dict(sorted(Counter(map(len, near)).items()))
    assert min(degrees) == degree and sum(d*c for d, c in degrees.items()) == 2*len(edges)
    print(f"N={order}: {len(edges)} edges, degree counts {degrees}.")
    return near


def check_witnesses():
    graphs = json.loads(Path(__file__).with_name("min-degree-hog-witnesses.json").read_text())
    n = 36
    near = check(n, 6, [tuple(pair) for pair in graphs[str(n)]])
    leave = [{j for j in range(n) if i != j and not row & near[j]}
             for i, row in enumerate(near)]
    assert all(len(row) == 5 for row in leave)
    assert {1, 2} <= leave[0] and 1 not in leave[2]
    print("N=36: the codegree leave contains the induced path 1–0–2.")
    for n, q, d, deleted in ((100, 11, 9, DELETED_AT_100), (144, 13, 11, DELETED_AT_144)):
        parent = classical(q)
        keep = sorted(set(range(len(parent)))-deleted)
        assert len(keep) == n
        check(n, d, induced_edges(parent, keep))
    for m, last in ((6, 25), (10, 84), (12, 125)):
        first = m+2 if m == 6 else m+1
        assert all(moment_bounds(q, m*m, m)[0] < 0 for q in range(first, last+1))
        assert moment_bounds(last+1, m*m, m)[0] >= 0
        print(f"N={m*m}: order-{first} through order-{last} planes fail the integer-moment test.")


def sat(m, budget):
    n = m*m
    pairs = list(combinations(range(n), 2))
    edge = {pair: i for i, pair in enumerate(pairs, 1)}
    pool = IDPool(start_from=len(edge)+1)

    def var(u, v):
        return edge[min(u, v), max(u, v)]

    with Cadical195() as solver:
        for v in range(n):
            solver.append_formula(CardEnc.equals([var(v, w) for w in range(n) if v != w],
                                                m, vpool=pool))
        for u, v in pairs:
            common = []
            for w in range(n):
                if w != u and w != v:
                    x = pool.id()
                    common.append(x)
                    solver.add_clause([-var(u, w), -var(v, w), x])
            solver.append_formula(CardEnc.atmost(common, 1, vpool=pool))
        for paired, groups in root_partitions(n, m, m):
            if paired == 0:
                continue
            fixed = []
            for (u, v), lit in edge.items():
                if u == 0:
                    on = v <= m
                elif v <= m:
                    on = v <= paired and u % 2 == 1 and v == u+1
                elif u <= m:
                    on = groups.get(v) == u
                else:
                    continue
                fixed.append(lit if on else -lit)
            solver.conf_budget(budget)
            result = solver.solve_limited(assumptions=fixed)
            if result is True:
                model = set(solver.get_model())
                edges = [pair for pair, i in edge.items() if i in model]
                check(n, m, edges)
                print(json.dumps(edges))
                return
            print(f"N={n}: root triangles {paired//2}: "
                  f"{'UNSAT' if result is False else 'budget'}.", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sat", type=int)
    parser.add_argument("--budget", type=int, default=10000)
    args = parser.parse_args()
    if args.sat:
        assert args.sat % 2 == 0
        sat(args.sat, args.budget)
    else:
        check_witnesses()


if __name__ == "__main__":
    main()
