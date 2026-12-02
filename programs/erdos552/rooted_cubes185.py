from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from subprocess import PIPE, Popen
from time import monotonic

from pysat.card import CardEnc
from pysat.formula import IDPool


def profiles(n, minimum, root, maximum):
    if not minimum <= root <= maximum or (n*minimum % 2 and minimum == maximum):
        return
    excesses = tuple(range(maximum-minimum+1))
    pair_types = tuple(combinations_with_replacement(excesses, 2))
    for p in range(root//2+1):
        for paired in combinations_with_replacement(pair_types, p):
            for single in combinations_with_replacement(excesses, root-2*p):
                x = tuple(v for pair in paired for v in pair) + single
                far = n-1-root*minimum+2*p-sum(x)
                if far >= 0:
                    yield p, x, far


def layout(root, minimum, p, x):
    cursor = root+1
    blocks = []
    fixed = {(0, v) for v in range(1, root+1)}
    fixed.update((v, v+1) for v in range(1, 2*p+1, 2))
    for parent, excess in enumerate(x, 1):
        size = minimum-1+excess-(parent <= 2*p)
        block = tuple(range(cursor, cursor+size))
        blocks.append(block)
        fixed.update((parent, v) for v in block)
        cursor += size
    forbidden = {tuple(sorted((a, b))) for i in range(0, 2*p, 2)
                 for a in blocks[i] for b in blocks[i+1]}
    return blocks, fixed, forbidden, cursor


def local_obstruction(root, minimum, maximum, profile):
    p, x, far = profile
    blocks, _, _, _ = layout(root, minimum, p, x)
    sizes = list(map(len, blocks))
    required = 0
    for i, size in enumerate(sizes):
        capacity = size + 2*(size//2) + sum(min(size, m) for j, m in enumerate(sizes)
                                             if j != i and not (i < 2*p and j == (i ^ 1)))
        missing = max(0, minimum*size-capacity)
        if missing > far:
            return True
        required += missing
    return required > maximum*far


def lex(clause, pool, left, right):
    prefix = None
    for a, b in zip(left, right):
        if a == b:
            continue
        pre = [] if prefix is None else [-prefix]
        clause([*pre, -a, b])
        same = pool.id()
        clause([*pre, a, b, same])
        clause([*pre, -a, -b, same])
        prefix = same


def encode(path, n, minimum, root, maximum, profile, local_only=False):
    p, x, _ = profile
    blocks, fixed, forbidden, cursor = layout(root, minimum, p, x)
    options = {e: i for i, e in enumerate((e for e in combinations(range(root+1, n), 2)
                                          if e not in forbidden), 1)}
    pool = IDPool(start_from=len(options)+1)
    edges = [[0]*n for _ in range(n)]
    for (u, v), var in options.items():
        edges[u][v] = edges[v][u] = var
    for u, v in fixed:
        edges[u][v] = edges[v][u] = -1
    with path.open("w+") as dimacs:
        dimacs.write("p cnf %12d %12d\n" % (0, 0))
        clauses = 0

        def clause(lits):
            nonlocal clauses
            clauses += 1
            dimacs.write(" ".join(map(str, lits)) + " 0\n")

        def atmost_one(lits):
            if len(lits) <= 4:
                for a, b in combinations(lits, 2):
                    clause([-a, -b])
                return
            prev = pool.id()
            clause([-lits[0], prev])
            for lit in lits[1:-1]:
                now = pool.id()
                clause([-lit, now])
                clause([-prev, now])
                clause([-lit, -prev])
                prev = now
            clause([-lits[-1], -prev])

        excess15 = []
        for row in edges[root+1:]:
            lits = [v for v in row if v > 0]
            known = row.count(-1)
            if minimum-known > len(lits):
                clause([])
                continue
            for c in CardEnc.atleast(lits, minimum-known, vpool=pool).clauses:
                clause(c)
            for c in CardEnc.atmost(lits, maximum-known, vpool=pool).clauses:
                clause(c)
            if (n, minimum, root, maximum) == (185, 13, 14, 15):
                high = pool.id()
                excess15.append(high)
                for c in CardEnc.atmost(lits, 14-known, vpool=pool).clauses:
                    clause([high, *c])
        if excess15:
            for c in CardEnc.atmost(excess15, 36-x.count(2), vpool=pool).clauses:
                clause(c)
        for a, b in combinations(range(n), 2):
            pairs = [(u, v) for u, v in zip(edges[a], edges[b]) if u and v]
            forced = pairs.count((-1, -1))
            if forced > 1:
                clause([])
            elif forced == 1:
                for u, v in pairs:
                    if u > 0 or v > 0:
                        clause([-lit for lit in (u, v) if lit > 0])
            elif len(pairs) > 1 and not (local_only and a > root):
                common = []
                for u, v in pairs:
                    if min(u, v) < 0:
                        common.append(max(u, v))
                    else:
                        both = pool.id()
                        clause([-u, -v, both])
                        common.append(both)
                atmost_one(common)

        def swap(groups):
            mapping = {}
            for aa, bb in groups:
                for a, b in zip(aa, bb):
                    mapping[a], mapping[b] = b, a
            left, right = [], []
            for (a, b), val in options.items():
                other = options[tuple(sorted((mapping.get(a, a), mapping.get(b, b))))]
                if val != other:
                    left.append(val)
                    right.append(other)
            lex(clause, pool, left, right)

        for block in [*blocks, range(cursor, n)]:
            for a, b in zip(block, block[1:]):
                swap([((a,), (b,))])
        for i in range(0, 2*p, 2):
            if x[i] == x[i+1]:
                swap([(blocks[i], blocks[i+1])])
            if i+3 < 2*p and x[i:i+2] == x[i+2:i+4]:
                swap([(blocks[i], blocks[i+2]), (blocks[i+1], blocks[i+3])])
        for i in range(2*p, root-1):
            if x[i] == x[i+1]:
                swap([(blocks[i], blocks[i+1])])
        dimacs.seek(0)
        dimacs.write("p cnf %12d %12d\n" % (pool.top, clauses))
    return fixed, options, pool.top, clauses


def valid(n, chosen, minimum, root, maximum, local_only=False):
    adj = [set() for _ in range(n)]
    for a, b in chosen:
        adj[a].add(b)
        adj[b].add(a)
    return (all(minimum <= len(row) <= maximum for row in adj) and len(adj[0]) == root
            and all(len(adj[a] & adj[b]) <= 1 for a, b in combinations(range(n), 2)
                    if not local_only or a <= root or any(v <= root for v in adj[a] & adj[b])))


if __name__ == "__main__":
    parser = ArgumentParser(description="Exact C4-free SAT cubes by rooted branch-type profiles.")
    parser.add_argument("--order", type=int, default=185)
    parser.add_argument("--minimum", type=int, default=13)
    parser.add_argument("--root", type=int, default=14)
    parser.add_argument("--maximum", type=int)
    parser.add_argument("--case", type=int)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--kissat", type=Path)
    parser.add_argument("--seconds", type=int, default=60)
    parser.add_argument("--local-only", action="store_true",
                        help="omit four-cycles entirely outside the root and its neighborhood")
    args = parser.parse_args()
    n, minimum, root = args.order, args.minimum, args.root
    maximum = args.maximum or (minimum + (n-1-minimum*(minimum-1))//(minimum-1))
    cases = list(profiles(n, minimum, root, maximum))
    if args.case is None:
        print(f"Profiles: {len(cases)}, by matching size {sorted(Counter(p for p, _, _ in cases).items())}.")
        print(f"Rejected by branch capacity: {sum(local_obstruction(root, minimum, maximum, c) for c in cases)}.")
        for i, profile in enumerate(cases):
            if not local_obstruction(root, minimum, maximum, profile):
                print(i, *profile)
        raise SystemExit
    if not 0 <= args.case < len(cases) or args.work is None or args.kissat is None:
        parser.error("select a listed --case and provide --work and --kissat")
    started = monotonic()
    profile = cases[args.case]
    print(f"Case {args.case}: {profile}", flush=True)
    if local_obstruction(root, minimum, maximum, profile):
        print("RESULT UNSAT (branch capacity)", flush=True)
        raise SystemExit
    tag = "local" if args.local_only else "case"
    path = args.work / f"{tag}-{n}-{minimum}-{root}-{args.case}.cnf"
    fixed, options, variables, clauses = encode(path, n, minimum, root, maximum, profile, args.local_only)
    print(f"CNF: {variables} variables, {clauses} clauses; build {monotonic()-started:.2f}s.", flush=True)
    with Popen([str(args.kissat), "-q", f"--time={args.seconds}", str(path)], stdout=PIPE, text=True) as solver:
        selected = set()
        for line in solver.stdout:
            if line.startswith("v "):
                selected.update(int(v) for v in line.split()[1:] if 0 < int(v) <= len(options))
        status = solver.wait()
    if status == 10:
        chosen = fixed | {e for e, var in options.items() if var in selected}
        assert valid(n, chosen, minimum, root, maximum, args.local_only)
        path.with_suffix(".edges").write_text("".join(f"{a} {b}\n" for a, b in sorted(chosen)))
    if status not in (0, 10, 20):
        raise SystemExit(f"Kissat exited with code {status}; CNF retained")
    path.unlink()
    result = {0: "UNKNOWN", 10: "LOCAL-SAT" if args.local_only else "SAT", 20: "UNSAT"}[status]
    print(f"RESULT {result} after {monotonic()-started:.2f}s.", flush=True)
