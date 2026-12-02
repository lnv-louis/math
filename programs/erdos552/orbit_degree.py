import argparse
import json
from collections import Counter
from itertools import combinations

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical195

from square_degree import check
from square_voltage import dihedral_group, group


def orbit_formula(solver, n, degree, permutations):
    pool = IDPool()
    edge = {}
    pairs = list(combinations(range(n), 2))
    representatives = []
    for u, v in pairs:
        if (u, v) in edge:
            continue
        lit = pool.id()
        representatives.append((u, v))
        for perm in permutations:
            edge[tuple(sorted((perm[u], perm[v])))] = lit

    def var(u, v):
        return edge[min(u, v), max(u, v)]

    seen = set()
    for u in range(n):
        if u in seen:
            continue
        seen.update(perm[u] for perm in permutations)
        lits = [var(u, v) for v in range(n) if v != u]
        solver.append_formula(CardEnc.equals(lits, degree, vpool=pool))

    for u, v in representatives:
        paths = Counter(tuple(sorted({var(u, w), var(v, w)}))
                        for w in range(n) if w != u and w != v)
        common = []
        for path, multiplicity in paths.items():
            if multiplicity > 1:
                solver.add_clause([-a for a in path])
            elif len(path) == 1:
                common.append(path[0])
            else:
                x = pool.id()
                solver.add_clause([-a for a in path]+[x])
                common.append(x)
        solver.append_formula(CardEnc.atmost(common, 1, vpool=pool))
    return edge


def normalize(solver, edge, moved, size, fixed, degree):
    for start in range(size, moved, size):
        first = edge[0, start]
        for v in range(start+1, start+size):
            solver.add_clause([-edge[0, v], first])
    if 0 < fixed <= size and degree % size == 0:
        per_fixed = degree//size
        for f in range(fixed):
            for i in range(moved//size):
                lit = edge[i*size, moved+f]
                solver.add_clause([lit if f*per_fixed <= i < (f+1)*per_fixed else -lit])


def search(n, degree, table, fixed, budget):
    size = len(table)
    moved = n-fixed
    assert 0 <= fixed < n and moved % size == 0
    permutations = [[i//size*size+table[g][i % size] for i in range(moved)]
                    + list(range(moved, n)) for g in range(size)]
    with Cadical195() as solver:
        edge = orbit_formula(solver, n, degree, permutations)
        normalize(solver, edge, moved, size, fixed, degree)
        solver.conf_budget(budget)
        answer = solver.solve_limited()
        if answer is True:
            model = set(solver.get_model())
            witness = {pair for pair, var in edge.items() if var in model}
            assert all(tuple(sorted((p[u], p[v]))) in witness
                       for p in permutations for u, v in witness)
            check(n, degree, witness)
            print(json.dumps(sorted(witness)))
        print(f"N={n}, d={degree}, |G|={size}, fixed={fixed}: "
              f"{'SAT' if answer else 'UNSAT' if answer is False else 'budget'}.")
    return answer


def check_encoding():
    tested = 0
    for n, moved, p in ((6, 6, 2), (6, 6, 3), (5, 3, 3), (6, 4, 2)):
        permutations = [[i//p*p+(i+j) % p for i in range(moved)]
                        + list(range(moved, n)) for j in range(p)]
        with Cadical195() as solver:
            edge = orbit_formula(solver, n, 2, permutations)
            literals = sorted(set(edge.values()))
            for mask in range(1 << len(literals)):
                selected = {lit for i, lit in enumerate(literals) if mask >> i & 1}
                near = [set() for _ in range(n)]
                for (u, v), lit in edge.items():
                    if lit in selected:
                        near[u].add(v)
                        near[v].add(u)
                wanted = (all(len(row) == 2 for row in near)
                          and all(len(a & b) <= 1 for a, b in combinations(near, 2)))
                assert solver.solve(assumptions=[lit if lit in selected else -lit
                                                 for lit in literals]) == wanted
                tested += 1
            unrestricted = solver.solve()
            normalize(solver, edge, moved, p, n-moved, 2)
            assert solver.solve() == unrestricted
    print(f"Orbit SAT encoding agrees with direct degree and codegree checks on {tested} graphs.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int)
    parser.add_argument("degree", type=int)
    parser.add_argument("factors", nargs="+", type=int)
    parser.add_argument("--dihedral", action="store_true")
    parser.add_argument("--fixed", type=int, default=0)
    parser.add_argument("--budget", type=int, default=200000)
    args = parser.parse_args()
    if args.dihedral:
        assert len(args.factors) == 1
        table, _ = dihedral_group(args.factors[0])
    else:
        table, _ = group(args.factors)
    search(args.n, args.degree, table, args.fixed, args.budget)


if __name__ == "__main__":
    main()
