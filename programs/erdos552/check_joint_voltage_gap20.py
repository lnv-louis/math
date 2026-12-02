from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from pysat.solvers import Solver

from repair185 import adjacent
from staged_gap20 import extension, labels, limited, write_witness


def audit(path, sheets, hard=False):
    n, cap = 47, 3 if sheets == 3 else 1
    shifts = {}
    for line in path.read_text().splitlines():
        u, v, r = map(int, line.split())
        assert 0 <= u < v < n and 0 <= r < sheets and (u,v) not in shifts
        shifts[u,v] = r
    graph = adjacent(n*sheets, ((u*sheets+i, v*sheets+(i+r)%sheets)
                                for (u,v),r in shifts.items() for i in range(sheets)))
    degree = min(map(len, graph))
    deficit = sum(max(0, 19-len(row)) for row in graph)//sheets
    codegrees = [len(a & b) for a,b in combinations(graph,2)]
    bad = [c for c in codegrees if c > cap]
    assert len(bad)%sheets == 0
    score = sum((c-cap)**2 for c in bad)
    assert score%sheets == 0
    assert score == 0 if hard else deficit == 0
    print(f"{path.name}: order {len(graph)}, minimum degree {degree}, maximum codegree {max(codegrees)}, "
          f"overfull pair orbits {len(bad)//sheets}, score {score//sheets}, "
          f"quotient degree deficit {deficit}.", flush=True)
    return shifts, score//sheets, deficit


def extend(path, shifts, budget):
    for group, cyclic in (("Z9", True), ("Z3xZ3", False)):
        formula = extension(47, shifts, cyclic)
        with Solver(name="cadical195", bootstrap_with=formula.clauses) as solver:
            result = limited(solver, budget)
            print(f"{path.name}: {group} extension {result}, "
                  f"{solver.accum_stats()['conflicts']} conflicts.", flush=True)
            if result:
                write_witness(path, 47, group, shifts, labels(formula.edges, solver), cyclic)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("path", type=Path, nargs="+")
    parser.add_argument("--sheets", type=int, choices=(3,9), default=3)
    parser.add_argument("--budget", type=int, default=1000000)
    parser.add_argument("--extend", action="store_true")
    parser.add_argument("--hard", action="store_true")
    args = parser.parse_args()
    for path in args.path:
        shifts, score, deficit = audit(path, args.sheets, args.hard)
        if args.extend and args.sheets == 3 and score == deficit == 0:
            extend(path, shifts, args.budget)
        if args.sheets == 9 and score == deficit == 0:
            write_witness(path, 47, "Z9", {e: r%3 for e,r in shifts.items()},
                          {e: r//3 for e,r in shifts.items()}, True)
