import argparse
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path
from random import Random

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from verify_deletion_screen import host


def repair(n, fixed, degree, budget):
    adj = [set() for _ in range(n)]
    for u, v in fixed:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(a & b) <= 1 for a, b in combinations(adj, 2))
    if min(map(len, adj)) >= degree:
        return True, fixed
    two_step = [set().union(*(adj[v] for v in row)) for row in adj]
    pool = IDPool()
    variables = {(u, v): pool.id((u, v)) for u, v in combinations(range(n), 2)
                 if v not in adj[u] and not adj[v] & two_step[u]}
    potential = [row.copy() for row in adj]
    for u, v in variables:
        potential[u].add(v)
        potential[v].add(u)
    clauses = []
    for u in range(n):
        missing = degree - len(adj[u])
        if missing <= 0:
            continue
        if len(potential[u]) < degree:
            return False, set()
        lits = [variables[tuple(sorted((u, v)))] for v in potential[u] - adj[u]]
        clauses.extend(CardEnc.atleast(lits, bound=missing, vpool=pool).clauses)
    for a, b in combinations(range(n), 2):
        for c, d in combinations(sorted(potential[a] & potential[b]), 2):
            if a > c:
                continue
            clause = [-variables[e] for u, v in ((a, c), (b, c), (a, d), (b, d))
                      if (e := tuple(sorted((u, v)))) in variables]
            assert clause
            clauses.append(clause)
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        solver.conf_budget(budget)
        status = solver.solve_limited()
        if not status:
            return status, set()
        model = set(solver.get_model())
    edges = fixed | {e for e, var in variables.items() if var in model}
    for u, v in edges - fixed:
        adj[u].add(v)
        adj[v].add(u)
    assert min(map(len, adj)) >= degree
    assert all(len(a & b) <= 1 for a, b in combinations(adj, 2))
    return True, edges


def search(n, edges, budget):
    results = Counter()
    for percentage in (0, 5, 10, 15, 20):
        for seed in range(1 if percentage == 0 else 4):
            released = Random(100*n + seed).sample(sorted(edges), len(edges)*percentage//100)
            status, witness = repair(n, edges - set(released), isqrt(n), budget)
            results[status] += 1
            if status is True:
                return results, witness
    return results, set()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--budget", type=int, default=4000)
    args = parser.parse_args()
    path = Path(__file__).with_name("degree_ten_twelve.tsv")
    path_edges = {(0, 1), (1, 2), (2, 3)}
    assert repair(4, path_edges, 2, args.budget)[0] is False
    assert repair(4, path_edges, 1, args.budget)[0] is True
    assert repair(4, set(), 2, args.budget)[0] is False
    assert repair(5, set(), 2, args.budget)[0] is True
    total = Counter()
    for row in path.read_text().splitlines()[1:]:
        order, kind, prime, degree, indices = row.split()
        n, q, lower = map(int, (order, prime, degree))
        if lower >= isqrt(n):
            continue
        removed = set(map(int, indices.split(",")))
        adj = host(kind, q)
        vertices = sorted(set(range(len(adj))) - removed)
        edges = {(u, v) for u, v in combinations(range(n), 2)
                 if vertices[v] in adj[vertices[u]]}
        results, witness = search(n, edges, args.budget)
        total.update(results)
        print(f"N={n}: SAT {results[True]}, restricted UNSAT {results[False]}, "
              f"budget-limited {results[None]}.", flush=True)
        if witness:
            print(sorted(witness), flush=True)
    print(f"Total: SAT {total[True]}, restricted UNSAT {total[False]}, "
          f"budget-limited {total[None]}.")
