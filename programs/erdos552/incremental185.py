from argparse import ArgumentParser
from itertools import combinations
from json import dumps, loads
from math import isqrt
from pathlib import Path
from random import Random
from time import monotonic

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from rooted_cubes185 import layout, lex, local_obstruction, profiles, second_root_splits, valid


class RootedSolver:
    def __init__(self, solver, n, minimum, root, maximum, profile, eager_outer=False):
        self.solver = solver
        self.n, self.minimum, self.root, self.maximum = n, minimum, root, maximum
        self.profile = profile
        p, x, _ = profile
        blocks, self.fixed, forbidden, cursor = layout(root, minimum, p, x)
        self.blocks = blocks
        self.options = tuple(e for e in combinations(range(root+1, n), 2) if e not in forbidden)
        self.pool = IDPool(start_from=len(self.options)+1)
        self.rows = [[0]*n for _ in range(n)]
        for i, (a, b) in enumerate(self.options, 1):
            self.rows[a][b] = self.rows[b][a] = i
        for a, b in self.fixed:
            self.rows[a][b] = self.rows[b][a] = -1
        self.encoded = set()
        deep = [d for d in second_root_splits(n, minimum, root, profile)
                if not local_obstruction(root, minimum, maximum, profile, d)]
        self.selectors = {}
        if not deep:
            return
        parent = deep[0][0]
        branch = blocks[parent]
        add = solver.add_clause
        excess15, child_excess = [], []
        for v, row in enumerate(self.rows[root+1:], root+1):
            lits = [i for i in row if i > 0]
            known = row.count(-1)
            if len(lits)+known < minimum or known > maximum:
                add([])
                continue
            for c in CardEnc.atleast(lits, minimum-known, vpool=self.pool).clauses:
                add(c)
            for c in CardEnc.atmost(lits, maximum-known, vpool=self.pool).clauses:
                add(c)
            cap15 = (n, minimum, root, maximum) == (185, 13, 14, 15)
            for d in range(minimum, maximum):
                if v not in branch and not (cap15 and d == 14):
                    continue
                high = self.pool.id()
                if cap15 and d == 14:
                    excess15.append(high)
                if v in branch:
                    child_excess.append(high)
                if d < known:
                    add([high])
                else:
                    for c in CardEnc.atmost(lits, d-known, vpool=self.pool).clauses:
                        add([high, *c])
        if excess15:
            for c in CardEnc.atmost(excess15, 36-x.count(2), vpool=self.pool).clauses:
                add(c)
        for _, m, slack in deep:
            select = self.selectors[m] = self.pool.id()
            match = set(zip(branch[:2*m:2], branch[1:2*m:2]))
            for a, b in combinations(branch, 2):
                edge = self.rows[a][b]
                add([-select, edge if (a, b) in match else -edge])
            for c in CardEnc.atmost(child_excess, slack, vpool=self.pool).clauses:
                add([-select, *c])
        self.amo(list(self.selectors.values()))

        for a, b in combinations(range(n), 2):
            if a <= root:
                self.add_pair(a, b)

        if eager_outer:
            for block in blocks:
                for a, b in combinations(block, 2):
                    self.add_pair(a, b)
            inner = set(branch)
            for a in branch:
                for b in range(root+1, n):
                    if b not in inner:
                        self.add_pair(min(a, b), max(a, b))

        # A swap outside the distinguished branch preserves every selector.
        for i, block in enumerate([*blocks, range(cursor, n)]):
            if i == parent:
                continue
            for a, b in zip(block, block[1:]):
                left = [self.rows[a][v] for v in range(root+1, n)
                        if v not in (a, b) and self.rows[a][v] > 0]
                right = [self.rows[b][v] for v in range(root+1, n)
                         if v not in (a, b) and self.rows[b][v] > 0]
                lex(add, self.pool, left, right)
        self.pivots = [self.rows[u][v] for u in branch for v in range(root+1, n)
                       if v not in branch and self.rows[u][v] > 0]

    def amo(self, lits):
        add = self.solver.add_clause
        if len(lits) <= 4:
            for a, b in combinations(lits, 2):
                add([-a, -b])
        elif len(lits) < 16:
            prev = self.pool.id()
            add([-lits[0], prev])
            for lit in lits[1:-1]:
                nxt = self.pool.id()
                add([-lit, nxt])
                add([-prev, nxt])
                add([-lit, -prev])
                prev = nxt
            add([-lits[-1], -prev])
        else:
            width = isqrt(len(lits)-1)+1
            rows = [self.pool.id() for _ in range((len(lits)+width-1)//width)]
            columns = [self.pool.id() for _ in range(width)]
            for i, lit in enumerate(lits):
                add([-lit, rows[i//width]])
                add([-lit, columns[i % width]])
            self.amo(rows)
            self.amo(columns)

    def add_pair(self, a, b):
        self.encoded.add((a, b))
        add = self.solver.add_clause
        candidates = [(u, v) for u, v in zip(self.rows[a], self.rows[b]) if u and v]
        forced = candidates.count((-1, -1))
        if forced > 1:
            add([])
        elif forced:
            for u, v in candidates:
                if max(u, v) > 0:
                    add([-i for i in (u, v) if i > 0])
        elif len(candidates) > 1:
            common = []
            for u, v in candidates:
                if min(u, v) < 0:
                    common.append(max(u, v))
                else:
                    indicator = self.pool.id()
                    add([-u, -v, indicator])
                    common.append(indicator)
            self.amo(common)

    def graph(self):
        chosen = self.fixed | {self.options[i-1] for i in self.solver.get_model()
                               if 0 < i <= len(self.options)}
        adj = [0]*self.n
        for a, b in chosen:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        return chosen, adj

    def solve(self, assumptions, seconds, budget, batch):
        start = monotonic()
        deadline = start+seconds
        solver = self.solver
        first = solver.accum_stats()["conflicts"]
        rounds = 0
        while monotonic() < deadline:
            remaining = budget - (solver.accum_stats()["conflicts"]-first)
            if remaining <= 0:
                break
            solver.conf_budget(min(remaining, 1200))
            status = solver.solve_limited(assumptions=assumptions)
            if status is False:
                return "UNSAT", None, rounds, monotonic()-start
            if status is None:
                continue
            chosen, adj = self.graph()
            bad = [((adj[a] & adj[b]).bit_count(), a, b)
                   for a, b in combinations(range(self.n), 2) if (adj[a] & adj[b]).bit_count() > 1]
            if not bad:
                assert valid(self.n, chosen, self.minimum, self.root, self.maximum)
                return "SAT", chosen, rounds, monotonic()-start
            for _, a, b in sorted(bad, reverse=True)[:batch]:
                assert (a, b) not in self.encoded
                self.add_pair(a, b)
            rounds += 1
        return "UNKNOWN", None, rounds, monotonic()-start

    def lookahead(self, assumptions, rng, limit):
        good, trail = self.solver.propagate(assumptions=assumptions)
        if not good:
            return False, None, ()
        assigned = {abs(i) for i in (*trail, *assumptions)}
        choices = [i for i in self.pivots if i not in assigned]
        best = None
        for i in rng.sample(choices, min(limit, len(choices))):
            sides = [self.solver.propagate(assumptions=[*assumptions, sign*i]) for sign in (1, -1)]
            size = tuple(len(t) if ok else 0 for ok, t in sides)
            score = (sum(not ok for ok, _ in sides), min(size), max(size))
            if best is None or score > best[0]:
                best = score, i, tuple(ok for ok, _ in sides)
        return (True, best[1], best[2]) if best else (True, None, ())


def run_profile(case, matches, args, record):
    n, minimum, root, maximum = 185, 13, 14, 15
    profile = args.profiles[case]
    with Solver(name="cadical195") as solver:
        start = monotonic()
        model = RootedSolver(solver, n, minimum, root, maximum, profile, args.eager_outer)
        record({"case": case, "event": "build", "elapsed": round(monotonic()-start, 3),
                "clauses": solver.nof_clauses(), "vars": solver.nof_vars()})
        hard = []

        def attempt(m, path, seconds):
            old = len(model.encoded)
            start_conflicts = solver.accum_stats()["conflicts"]
            result, witness, rounds, elapsed = model.solve([model.selectors[m], *path], seconds,
                                                           args.conflicts, args.batch)
            record({"case": case, "matches": m, "path": path, "state": result,
                    "seconds": seconds, "elapsed": round(elapsed, 3), "rounds": rounds,
                    "conflicts": solver.accum_stats()["conflicts"]-start_conflicts,
                    "added_pairs": len(model.encoded)-old, "pairs": len(model.encoded)})
            if witness:
                (args.work / f"case-{case}-m{m}.edges").write_text(
                    "".join(f"{u} {v}\n" for u, v in sorted(witness)))
            return result

        for m in matches:
            result = attempt(m, [], args.seconds)
            if result == "SAT":
                return
            if result == "UNKNOWN":
                hard.append(m)
        if hard and args.split_seconds:
            m = hard[0]
            rng = Random(case+m)

            def close(path, method):
                record({"case": case, "matches": m, "path": path,
                        "state": "UNSAT", "method": method, "elapsed": 0})
                return "UNSAT"

            def descend(path, depth):
                sat, pivot, sides = model.lookahead([model.selectors[m], *path], rng, 12)
                record({"case": case, "matches": m, "event": "lookahead", "path": path,
                        "pivot": pivot, "consistent": sat, "sides": sides})
                if not sat:
                    return close(path, "propagation")
                if pivot is None:
                    return "UNKNOWN"
                results = []
                for sign, ok in zip((1, -1), sides):
                    child = [*path, sign*pivot]
                    result = attempt(m, child, args.split_seconds) if ok else close(child, "propagation")
                    if result == "UNKNOWN" and depth > 1:
                        result = descend(child, depth-1)
                    if result == "SAT":
                        return result
                    results.append(result)
                return close(path, "both children") if results == ["UNSAT", "UNSAT"] else "UNKNOWN"

            if args.split_depth:
                descend([], args.split_depth)


def verify_small(eager_outer):
    count = rounds = 0
    for n in range(17, 25):
        for k in (4, 5):
            maximum = k+(n-1-k*(k-1))//(k-1)
            cases = list(profiles(n, k, k, maximum))
            outcomes = []
            for profile in cases[:1] if k == 4 else cases:
                with Solver(name="cadical195") as solver:
                    model = RootedSolver(solver, n, k, k, maximum, profile, eager_outer)
                    for selector in model.selectors.values():
                        status, _, added, _ = model.solve([selector], 5, 10000, 16)
                        assert status != "UNKNOWN"
                        outcomes.append(status)
                        count += 1
                        rounds += added
            assert ("SAT" in outcomes) == (k == 4), (n, k, outcomes)
    assert rounds > 0
    print(f"N=17..24: recovered degree 4 and excluded degree 5 in {count} assumption cubes; "
          f"generated constraints in {rounds} lazy rounds.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Shared CaDiCaL solver for one rooted order-185 profile.")
    parser.add_argument("case", type=int, nargs="?")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--eager-outer", action="store_true",
                        help="preload pair constraints within branches and at the distinguished branch")
    parser.add_argument("--seconds", type=float, default=15)
    parser.add_argument("--split-seconds", type=float, default=10)
    parser.add_argument("--split-depth", type=int, default=1)
    parser.add_argument("--conflicts", type=int, default=30000)
    parser.add_argument("--batch", type=int, default=256)
    args = parser.parse_args()
    if args.verify:
        verify_small(args.eager_outer)
        raise SystemExit
    args.profiles = list(profiles(185, 13, 14, 15))
    if (args.case is None or args.work is None or not 0 <= args.case < len(args.profiles)
            or min(args.seconds, args.conflicts, args.batch) <= 0
            or min(args.split_seconds, args.split_depth) < 0):
        parser.error("invalid profile, time, depth, conflicts or batch limit")
    profile = args.profiles[args.case]
    path = args.work / f"profile-{args.case}.jsonl"
    closed = set()
    if path.exists():
        for line in path.read_text().splitlines():
            row = loads(line)
            if row.get("path") == [] and row.get("state") == "UNSAT":
                closed.add(row["matches"])
    matches = [m for s in second_root_splits(185, 13, 14, profile)
               if not local_obstruction(14, 13, 15, profile, s)
               and (m := s[1]) not in closed]
    with path.open("a") as log:
        def record(row):
            line = dumps(row)
            print(line, flush=True)
            print(line, file=log, flush=True)
        if matches:
            run_profile(args.case, matches, args, record)
