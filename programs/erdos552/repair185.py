from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
from time import monotonic

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver


def adjacent(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def cycles(adj):
    for a, b in combinations(range(len(adj)), 2):
        for c, d in combinations(sorted(adj[a] & adj[b]), 2):
            if a < c:
                yield ((a, c), (a, d), tuple(sorted((b, c))), tuple(sorted((b, d))))


def two_step(adj):
    return [set().union(*(adj[v] for v in row)) for row in adj]


def short_clauses(potential, variables):
    for a, b in combinations(range(len(potential)), 2):
        paths = [[], [], []]
        for c in potential[a] & potential[b]:
            lits = tuple(-variables[e] for u in (a, b) if (e := tuple(sorted((u, c)))) in variables)
            paths[len(lits)].append((c, lits))
        for (c, left), (d, right) in combinations(paths[0] + paths[1], 2):
            if a < min(c, d):
                yield left + right
        for c, _ in paths[0]:
            for d, right in paths[2]:
                if a < min(c, d):
                    yield right


def repair(n, seed, region, degree, budget, boundary=False, *, incident=(), seconds=None):
    deadline = None if seconds is None else monotonic() + seconds

    def free(u, v):
        return (u in incident or v in incident
                or ((u in region or v in region) if boundary else (u in region and v in region)))

    fixed = {(u, v) for u, v in seed if not free(u, v)}
    base = adjacent(n, fixed)
    reach = two_step(base)
    pool = IDPool()
    variables = {(u, v): pool.id((u, v)) for u, v in combinations(range(n), 2)
                 if free(u, v) and not (base[v] & reach[u])}
    by_vertex = [[] for _ in range(n)]
    for (u, v), var in variables.items():
        by_vertex[u].append(var)
        by_vertex[v].append(var)
    unseen = [e for e in seed if e in variables]
    clauses = []
    for v, row in enumerate(base):
        missing = degree - len(row)
        if missing > len(by_vertex[v]):
            return False, set(), 0, len(variables)
        if missing > 0:
            clauses.extend(CardEnc.atleast(by_vertex[v], missing, vpool=pool).clauses)

    potential = adjacent(n, fixed | variables.keys())
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        for clause in short_clauses(potential, variables):
            solver.add_clause(clause)
        solver.set_phases([variables[e] for e in unseen])
        rounds = 0
        while (remaining := budget - solver.accum_stats()["conflicts"]) > 0:
            if deadline is not None and monotonic() >= deadline:
                break
            solver.conf_budget(remaining if deadline is None else min(remaining, 2000))
            result = solver.solve_limited()
            rounds += 1
            if result is None and deadline is not None:
                continue
            if result is not True:
                return result, set(), rounds, len(variables)
            model = set(solver.get_model())
            edges = fixed | {e for e, var in variables.items() if var in model}
            adj = adjacent(n, edges)
            assert min(map(len, adj)) >= degree
            blocked = 0
            for cycle in cycles(adj):
                solver.add_clause([-variables[e] for e in cycle if e in variables])
                blocked += 1
            if not blocked:
                return True, edges, rounds, len(variables)
    return None, set(), rounds, len(variables)


def region_for(adj, deficient, size, rng):
    region = set(deficient)
    while len(region) < size:
        frontier = sorted(set().union(*(adj[v] for v in region)) - region)
        if not frontier:
            frontier = sorted(set(range(len(adj))) - region)
        region.add(rng.choice(frontier))
    return region


def load(path, n):
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    assert all(0 <= u < v < n for u, v in rows) and len(set(rows)) == len(rows)
    assert not any(cycles(adjacent(n, rows)))
    return set(rows)


def has_clique(neighbors, eligible, target):
    if target == 0:
        return True
    while eligible.bit_count() >= target:
        bit = eligible & -eligible
        eligible ^= bit
        if has_clique(neighbors, eligible & neighbors[bit.bit_length()-1], target-1):
            return True
    return False


def inspect(adj, deficient):
    for root in sorted(deficient):
        blocked = Counter()
        for v in set(range(len(adj))) - adj[root] - {root}:
            paths = [(root, x, y, v) for x in adj[root] for y in adj[x] & adj[v] if y != root]
            path_edges = {tuple(sorted((a, b))) for path in paths for a, b in zip(path, path[1:])}
            assert len(path_edges) == 3*len(paths)
            blocked[len(paths)] += 1
        print(f"Root {root}: length-three blockers {sorted(blocked.items())}")
        old = [row - {root} for v, row in enumerate(adj) if v != root]
        defect = [sum(1 << v for v, other in enumerate(old) if u != v and not row & other)
                  for u, row in enumerate(old)]
        size = len(adj[root])
        all_vertices = (1 << len(old))-1
        while has_clique(defect, all_vertices, size+1):
            size += 1
        print(f"Root {root}: exact maximum degree retaining old induced graph is {size}.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Exact SAT completion after releasing a sampled neighborhood.")
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--sizes", type=int, nargs="+", default=[16, 24, 32])
    parser.add_argument("--trials", type=int, default=8)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--budget", type=int, default=20000)
    parser.add_argument("--boundary", action="store_true", help="also allow edges crossing the region boundary")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--inspect", action="store_true", help="report rooted obstructions without running SAT")
    args = parser.parse_args()
    n, degree = 185, 12
    seed = load(args.checkpoint, n)
    adj = adjacent(n, seed)
    deficient = {v for v, row in enumerate(adj) if len(row) < degree}
    if args.inspect:
        inspect(adj, deficient)
        raise SystemExit
    if args.output is None:
        parser.error("SAT search requires --output")
    if any(not len(deficient) <= size <= n for size in args.sizes) or min(args.budget, args.trials) <= 0:
        parser.error("invalid sizes, conflict budget, or trial count")
    rng = Random(args.seed)
    outcomes = Counter()
    print(f"{args.checkpoint.name}: deficient {[(v, len(adj[v])) for v in sorted(deficient)]}", flush=True)
    for size in args.sizes:
        for trial in range(args.trials):
            region = region_for(adj, deficient, size, rng)
            print(f"Region {size}/{trial}: {','.join(map(str, sorted(region)))}", flush=True)
            status, edges, rounds, variables = repair(n, seed, region, degree, args.budget, args.boundary)
            print(f"Result {status}; rounds {rounds}; edge variables {variables}", flush=True)
            outcomes[status] += 1
            if status is True:
                args.output.write_text("".join(f"{u} {v}\n" for u, v in sorted(edges)))
                print(f"Verified witness at {args.output}", flush=True)
                break
        if outcomes[True]:
            break
    print(f"Total: SAT {outcomes[True]}, restricted UNSAT {outcomes[False]}, "
          f"budget-limited {outcomes[None]}.")
