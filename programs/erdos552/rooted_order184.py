from argparse import ArgumentParser
from itertools import combinations


def rooted_model(n, k, pairs, Solver, CardEnc, IDPool, budget):
    assert 0 <= 2*pairs <= k
    branches = []
    start = k + 1
    for i in range(k):
        stop = start + k - 1 - (i < 2*pairs)
        branches.append(range(start, stop))
        start = stop
    if start > n:
        return False, 0, 0
    owner = {v: i+1 for i, branch in enumerate(branches) for v in branch}
    fixed = {(0, i) for i in range(1, k+1)}
    fixed.update((i, i+1) for i in range(1, 2*pairs+1, 2))
    fixed.update((i, v) for v, i in owner.items())
    forbidden = {(i, v) for v, parent in owner.items() for i in range(1, k+1)
                 if i != parent}
    for i in range(0, 2*pairs, 2):
        forbidden.update((u, v) for u in branches[i] for v in branches[i+1])
    options = [(u, v) for u, v in combinations(range(1, n), 2)
               if not (v <= k or (u, v) in fixed or (u, v) in forbidden)]
    ids = {e: i for i, e in enumerate(options, 1)}
    pool = IDPool(start_from=len(options)+1)
    incident = [[] for _ in range(n)]
    degrees = [0]*n
    for u, v in fixed:
        degrees[u] += 1
        degrees[v] += 1
    for (u, v), i in ids.items():
        incident[u].append(i)
        incident[v].append(i)
    clauses = []
    for v in range(1, n):
        clauses.extend(CardEnc.atleast(incident[v], max(0, k-degrees[v]), vpool=pool).clauses)
    for i, branch in enumerate(branches, 1):
        for v in range(k+1, n):
            lits = [ids[e] for w in branch if (e := tuple(sorted((v, w)))) in ids]
            if v >= start and (i, v) in ids:
                partner = ((i-1) ^ 1) + 1
                if i <= 2*pairs and (partner, v) in ids:
                    clauses.append([-ids[i, v], -ids[partner, v]])
            clauses.extend(CardEnc.atmost(lits, 1, vpool=pool).clauses)
    for v in range(start, n):
        clauses.extend(CardEnc.atmost(
            [ids[i, v] for i in range(1, k+1)], 1, vpool=pool).clauses)
    remaining = budget
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        blocked = set()
        for round_no in range(1, 101):
            s.conf_budget(remaining)
            val = s.solve_limited()
            if not val:
                return val, round_no, len(blocked)
            adj = [set() for _ in range(n)]
            chosen = fixed | {options[i-1] for i in s.get_model() if 0 < i <= len(options)}
            for u, v in chosen:
                adj[u].add(v)
                adj[v].add(u)
            assert min(map(len, adj)) >= k and len(adj[0]) == k
            fresh = set()
            for u, v in combinations(range(n), 2):
                for a, b in combinations(adj[u] & adj[v], 2):
                    fresh.add(tuple(sorted(-ids[e] for x, y in ((u, a), (u, b), (v, a), (v, b))
                                           if (e := tuple(sorted((x, y)))) in ids)))
            if not fresh:
                print(sorted(chosen), flush=True)
                return True, round_no, len(blocked)
            for clause in sorted(fresh - blocked):
                s.add_clause(clause)
            blocked.update(fresh)
            remaining = budget-s.accum_stats()["conflicts"]
            if remaining <= 0:
                return None, round_no, len(blocked)
        return None, 100, len(blocked)


if __name__ == "__main__":
    from pysat.card import CardEnc
    from pysat.formula import IDPool
    from pysat.solvers import Solver

    parser = ArgumentParser(description="Bounded rooted search for a C4-free graph.")
    parser.add_argument("degree", type=int, choices=(12, 13))
    parser.add_argument("pairs", type=int, choices=range(7))
    parser.add_argument("--order", type=int, choices=(184, 185), default=184)
    parser.add_argument("--budget", type=int, default=10000)
    args = parser.parse_args()
    outcome = rooted_model(args.order, args.degree, args.pairs, Solver, CardEnc, IDPool, args.budget)
    print(f"k={args.degree}, pairs={args.pairs}: result={outcome[0]}, rounds={outcome[1]}, cycle clauses={outcome[2]}")
