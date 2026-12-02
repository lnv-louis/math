from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from time import monotonic

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from repair185 import adjacent, has_clique
from verify import polarity


def build(n, base, degree, root_degree, linked, trim):
    pool = IDPool()
    keep = {e: pool.id() for e in sorted(base)}
    adj = adjacent(n, base)
    attach = [[pool.id() for _ in range(n)] for _ in range(2)]
    clauses = []

    def card(lits, bound, at_least=False):
        if at_least and bound > len(lits) or not at_least and bound < 0:
            clauses.append([])
        elif at_least and bound > 0:
            clauses.extend(CardEnc.atleast(lits, bound, vpool=pool).clauses)
        elif not at_least and bound < len(lits):
            clauses.extend(CardEnc.atmost(lits, bound, vpool=pool).clauses)

    def old(u, v):
        return keep[min(u, v), max(u, v)]

    for v, row in enumerate(adj):
        new = [a[v] for a in attach]
        card([old(v, u) for u in sorted(row)] + new, degree, True)
        for a in attach:
            # At most one neighbor of v can remain attached to this root.
            card([a[u] for u in sorted(row)] + [-i for i in new], len(row)-degree+3)
        for u, w in combinations(sorted(row), 2):
            for a in attach:
                clauses.append([-a[u], -a[w], -old(v, u), -old(v, w)])

    both = [pool.id() for _ in range(n)]
    clauses.extend([-a, -b, c] for a, b, c in zip(*attach, both))
    card(both, 1)
    for i, a in enumerate(attach):
        card(a, (root_degree if i == 0 else degree)-linked, True)
    if linked:
        for (u, v), e in keep.items():
            clauses.extend([[-e, -attach[0][u], -attach[1][v]],
                            [-e, -attach[0][v], -attach[1][u]]])
    if trim is not None:
        card([-v for v in keep.values()], trim)
    variables = dict(keep)
    variables.update({(v, n+i): x for i, a in enumerate(attach) for v, x in enumerate(a)})
    return clauses, variables, {(n, n+1)} if linked else set()


def valid(n, edges, degree):
    adj = adjacent(n, edges)
    return min(map(len, adj)) >= degree and all(len(a & b) <= 1 for a, b in combinations(adj, 2))


def verify():
    checks = 0
    core = {(0, 1), (1, 2)}
    for degree in (1, 2, 3):
        for root in (degree, degree+1):
            for link in (0, 1):
                for trim in (None, 0, 1):
                    cnf, possible, required = build(3, core, degree, root, link, trim)
                    feasible = any(valid(5, required | set(es), degree)
                                   and sum(3 in e for e in required | set(es)) >= root
                                   and (trim is None or len(core - set(es)) <= trim)
                                   for k in range(len(possible)+1) for es in combinations(possible, k))
                    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
                        assert solver.solve() == feasible
                    checks += 1
    print(f"{checks} polarity-attachment decisions agree with exhaustive graphs.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--linked", action="store_true")
    parser.add_argument("--root-degree", type=int, default=12)
    parser.add_argument("--trim", type=int)
    parser.add_argument("--budget", type=int, default=1000000)
    parser.add_argument("--seconds", type=float, default=90)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.verify:
        verify()
        raise SystemExit
    n, base = polarity(13)
    clauses, choices, required = build(n, base, 12, args.root_degree, args.linked, args.trim)
    start = monotonic()
    print(f"linked={args.linked} root_degree={args.root_degree} trim={args.trim}: {len(clauses)} clauses", flush=True)
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        solver.set_phases([var for e, var in choices.items() if e in base])
        status = None
        while monotonic()-start < args.seconds:
            left = args.budget - solver.accum_stats()["conflicts"]
            if left <= 0:
                break
            solver.conf_budget(min(left, 3000))
            status = solver.solve_limited()
            if status is not None:
                break
        print(f"Result: {status}; conflicts {solver.accum_stats()['conflicts']}; {monotonic()-start:.2f}s", flush=True)
        if status:
            model = set(solver.get_model())
            edges = required | {e for e, x in choices.items() if x in model}
            assert valid(n+2, edges, 12)
            core = adjacent(n, {e for e in edges if e[1] < n})
            comp = [sum(1 << v for v in range(n) if v != u and not (core[u] & core[v])) for u in range(n)]
            print(f"Verified degree-12 witness: {len(base-edges)} trimmed edges; "
                  f"the core admits a compatible 13-set: {has_clique(comp, (1 << n)-1, 13)}.", flush=True)
            if args.output:
                args.output.write_text("".join(f"{u} {v}\n" for u, v in sorted(edges)))
