import argparse
import json
from itertools import combinations, product

from pysat.card import CardEnc
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

from exact_min_degree import verify


def group(factors):
    labels = list(product(*(range(f) for f in factors)))
    index = {x: i for i, x in enumerate(labels)}
    add = [[index[tuple((x+y) % f for x, y, f in zip(a, b, factors))]
            for b in labels] for a in labels]
    neg = [row.index(0) for row in add]
    return add, neg


def dihedral_group(r):
    mul = [[(i+j) % 2*r+(a+(-1)**i*b) % r
            for j, b in product(range(2), range(r))]
           for i, a in product(range(2), range(r))]
    return mul, [row.index(0) for row in mul]


def search(k, add, neg, mode, budget):
    m = len(add)
    pairs = list(combinations(range(k), 2))
    pool = IDPool()
    cnf = CNF()

    def edge(i, j, a):
        if i > j:
            i, j, a = j, i, neg[a] if mode == "translation" else a
        return pool.id(("edge", i, j, a))

    for i, j in pairs:
        cnf.extend(CardEnc.equals([edge(i, j, a) for a in range(m)], 1, vpool=pool))
        if i == 0:
            cnf.append([edge(i, j, 0)])
    for j in range(2, k-1):
        for a in range(m):
            for b in range(a+1):
                cnf.append([-edge(1, j, a), -edge(1, j+1, b)])
    for i, j in pairs:
        middle = [r for r in range(k) if r not in (i, j)]
        paths = {r: [pool.id(("path", i, j, r, a)) for a in range(m)] for r in middle}
        for a in range(m):
            cnf.extend(CardEnc.atmost([paths[r][a] for r in middle], 1, vpool=pool))
        for r in middle:
            cnf.extend(CardEnc.equals(paths[r], 1, vpool=pool))
            for a, b in product(range(m), repeat=2):
                x = add[neg[a] if mode == "reflection" else a][b]
                cnf.append([-edge(i, r, a), -edge(r, j, b), paths[r][x]])
    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        solver.conf_budget(budget)
        result = solver.solve_limited()
        if not result:
            return ("UNSAT" if result is False else "budget"), None
        model = set(solver.get_model())
    return "SAT", [next(a for a in range(m) if edge(i, j, a) in model) for i, j in pairs]


def verify_lift(k, add, neg, mode, values):
    m = len(add)
    pairs = list(combinations(range(k), 2))
    assert len(values) == len(pairs) and all(0 <= a < m for a in values)
    edges = [(i*m+x, j*m+add[neg[x] if mode == "reflection" else x][a])
             for (i, j), a in zip(pairs, values) for x in range(m)]
    verify(k*m, k-1, edges)
    assert len(edges) == k*m*(k-1)//2
    assert all(sum(i in e for e in edges) == k-1 for i in range(k*m))
    return len(edges)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("k", type=int)
    parser.add_argument("factors", type=int, nargs="+")
    parser.add_argument("--mode", choices=("translation", "reflection", "dihedral"), required=True)
    parser.add_argument("--budget", type=int, default=200000)
    args = parser.parse_args()
    if args.mode == "dihedral":
        if len(args.factors) != 1:
            parser.error("dihedral mode takes one factor (the rotation order)")
        add, neg = dihedral_group(args.factors[0])
    else:
        add, neg = group(args.factors)
    status, values = search(args.k, add, neg, args.mode, args.budget)
    if values is not None:
        edges = verify_lift(args.k, add, neg, args.mode, values)
    else:
        edges = None
    print(json.dumps(dict(k=args.k, factors=args.factors, mode=args.mode, budget=args.budget,
                          status=status, values=values, edges=edges)))


if __name__ == "__main__":
    main()
