from argparse import ArgumentParser
from itertools import combinations, product
from math import comb
from pathlib import Path
from time import monotonic

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from repair185 import adjacent


def circulants():
    n = 37
    for steps in combinations(range(1, 19), 6):
        neighbors = {s % n for s in (*steps, *(-x for x in steps))}
        co = [sum((u+d) % n in neighbors for u in neighbors) for d in range(1, 19)]
        if max(co) <= 5:
            yield sum(k*(k-1)//2 for k in co), steps


def canonical(steps):
    return min(tuple(sorted(min(w, 37-w) for s in steps if (w := a*s % 37)))
               for a in range(1, 19))


def nearby():
    for n, degree in ((38, 13), (38, 14), (39, 14)):
        mask = (1 << n)-1
        valid = 0
        for steps in combinations(range(1, (n+1)//2), degree//2):
            neighbors = sum((1 << i) + (1 << (n-i)) for i in steps)
            if degree % 2:
                neighbors |= 1 << (n//2)
            valid += all((neighbors & (((neighbors << d) & mask) | (neighbors >> (n-d)))).bit_count() <= 5
                         for d in range(1, n//2+1))
        print(f"Base order {n}, degree {degree}: {valid} of {comb((n-1)//2, degree//2)} "
              "circulants pass the common-neighbor bound.")


def base_edges(n, steps):
    return {(min(u, v), max(u, v)) for u in range(n) for s in steps if (v := (u+s) % n) != u}


def forest(adj):
    unseen = set(range(len(adj)))
    while unseen:
        stack = [min(unseen)]
        unseen.remove(stack[0])
        while stack:
            u = stack.pop()
            for v in sorted(adj[u] & unseen):
                unseen.remove(v)
                stack.append(v)
                yield min(u, v), max(u, v)


def linear_obstruction(n, edges):
    adj = adjacent(n, edges)
    unknown = edges - set(forest(adj))
    ids = {e: i for i, e in enumerate(sorted(unknown))}
    echelon = {}

    def path(a, c, b):
        return {ids[e]: 1 if u < v else -1 for u, v in ((a, c), (c, b))
                if (e := (min(u, v), max(u, v))) in ids}

    def axpy(row, other, scale):
        for x, v in other.items():
            w = (row.get(x, 0) + v*scale) % 5
            if w:
                row[x] = w
            else:
                row.pop(x, None)

    def reduce(row):
        for x in sorted(echelon):
            if x in row:
                axpy(row, echelon[x], -row[x])

    others = []
    for a, b in combinations(range(n), 2):
        middle = sorted(adj[a] & adj[b])
        if len(middle) < 2:
            continue
        paths = [path(a, c, b) for c in middle]
        others.append((a, b, middle, paths))
        if len(middle) == 5:
            row = {}
            for two_step in paths:
                axpy(row, two_step, 1)
            reduce(row)
            if row:
                x = min(row)
                echelon[x] = {i: c*pow(row[x], -1, 5) % 5 for i, c in row.items()}
    for a, b, middle, paths in others:
        for i, j in combinations(range(len(paths)), 2):
            row = {}
            axpy(row, paths[i], 1)
            axpy(row, paths[j], -1)
            reduce(row)
            if not row:
                return len(echelon), (a, b, middle[i], middle[j])
    return len(echelon), None


def encode(n, edges, fibers, reflected=False):
    pool = IDPool()
    adj = adjacent(n, edges)
    clauses = []

    def values():
        lits = [pool.id() for _ in range(fibers)]
        clauses.extend(CardEnc.equals(lits, 1, vpool=pool).clauses)
        return lits

    choice = {e: values() for e in sorted(edges)}

    def oriented(a, b):
        if a < b:
            return choice[a, b]
        row = choice[b, a]
        return row if reflected else [row[-i % fibers] for i in range(fibers)]

    for u, v in forest(adj):
        clauses.append([oriented(u, v)[0]])

    for a, b in combinations(range(n), 2):
        middle = sorted(adj[a] & adj[b])
        if len(middle) <= 1:
            continue
        if len(middle) > fibers:
            return [[]], choice
        sums = []
        for c in middle:
            row = values()
            sums.append(row)
            left, right = oriented(a, c), oriented(c, b)
            for i, j in product(range(fibers), repeat=2):
                clauses.append([-left[i], -right[j], row[((-i if reflected else i)+j) % fibers]])
        for left, right in combinations(sums, 2):
            clauses.extend([-u, -v] for u, v in zip(left, right))
    return clauses, choice


def lift(edges, fibers, reflected=False):
    return {(u*fibers+i, v*fibers+((-i if reflected else i)+x) % fibers) for (u, v), x in edges.items()
            for i in range(fibers)}


def no_four_cycles(n, edges):
    return all(len(a & b) < 2 for a, b in combinations(adjacent(n, edges), 2))


def verify():
    checks = 0
    for n, edges in [(4, base_edges(4, [1])), (4, base_edges(4, [1, 2])),
                     (5, base_edges(5, [1, 2]))]:
        for fibers in (2, 3):
            clauses, choice = encode(n, edges, fibers)
            expected = any(no_four_cycles(n*fibers, lift(dict(zip(choice, volts)), fibers))
                           for volts in product(range(fibers), repeat=len(edges)))
            with Solver(name="cadical195", bootstrap_with=clauses) as solver:
                assert solver.solve() == expected
            checks += 1
    print(f"{checks} voltage SAT decisions agree with exhaustive lifts.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--linear", action="store_true")
    parser.add_argument("--nearby", action="store_true")
    parser.add_argument("--case", type=int, default=0)
    parser.add_argument("--budget", type=int, default=1000000)
    parser.add_argument("--seconds", type=float, default=90)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.verify:
        verify()
        raise SystemExit
    if args.nearby:
        nearby()
        raise SystemExit
    filtered = list(circulants())
    candidates = sorted((score, steps) for score, steps in filtered if steps == canonical(steps))
    if args.list:
        print(f"{len(filtered)} of 18564 degree-12 circulants pass the common-neighbor bound; "
              f"{len(candidates)} representatives up to multiplication of steps.")
        print(f"The number of base four-cycles ranges from {37*candidates[0][0]//2} "
              f"to {37*candidates[-1][0]//2} among these bases.")
        raise SystemExit
    if args.linear:
        closed = 0
        for i, (_, steps) in enumerate(candidates):
            rank, collision = linear_obstruction(37, base_edges(37, steps))
            print(f"case {i}: rank {rank}/186; forced collision {collision}", flush=True)
            closed += collision is not None
        print(f"The saturated-pair equations refute {closed} of {len(candidates)} orbit representatives.")
        raise SystemExit
    profile, steps = candidates[args.case]
    clauses, choice = encode(37, base_edges(37, steps), 5)
    print(f"case {args.case}: steps {steps}, {37*profile//2} base four-cycles, {len(clauses)} clauses", flush=True)
    start = monotonic()
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        result = None
        while monotonic()-start < args.seconds:
            left = args.budget - solver.accum_stats()["conflicts"]
            if left <= 0:
                break
            solver.conf_budget(min(left, 3000))
            result = solver.solve_limited()
            if result is not None:
                break
        print(f"Result: {result}; conflicts {solver.accum_stats()['conflicts']}; {monotonic()-start:.2f}s", flush=True)
        if result:
            model = set(solver.get_model())
            edges = lift({e: next(i for i, x in enumerate(row) if x in model)
                          for e, row in choice.items()}, 5)
            assert no_four_cycles(185, edges) and all(len(row) == 12 for row in adjacent(185, edges))
            if args.output:
                args.output.write_text("".join(f"{u} {v}\n" for u, v in sorted(edges)))
            print("Verified a 12-regular C4-free lift.", flush=True)
