from argparse import ArgumentParser
from hashlib import sha256
from json import dumps
from pathlib import Path
from random import Random
from time import monotonic

from repair185 import adjacent, load, repair


def regions(adj, roots, seed):
    rng = Random(seed)
    radius1 = roots.union(*(adj[u] for u in roots))
    radius2 = radius1.union(*(adj[u] for u in radius1))
    order = set(range(len(adj)))
    weights = [0]*len(adj)
    for root in sorted(roots):
        candidates = []
        for v in sorted(order - adj[root] - {root}):
            paths = [(x, y) for x in sorted(adj[root]) for y in sorted(adj[x] & adj[v]) if y != root]
            candidates.append((len(paths), len(adj[v]), rng.random(), v, paths))
        candidates.sort()
        for _, _, _, v, paths in candidates[:24]:
            weights[v] += 1
            for x, y in paths:
                weights[x] += 1
                weights[y] += 2
    fringe = sorted(order - radius1, key=lambda v: (v not in radius2, -weights[v], rng.random()))
    return radius1, radius2, fringe


def verify():
    from itertools import combinations

    rng = Random(1185)
    n, tested = 6, 0
    universe = list(combinations(range(n), 2))
    counts = {True: 0, False: 0}

    def c4_free(adj):
        return all(len(adj[u] & adj[v]) <= 1 for u, v in universe)

    for trial in range(16):
        seed = set()
        for e in rng.sample(universe, len(universe)):
            if rng.randrange(2) and c4_free(adjacent(n, seed | {e})):
                seed.add(e)
        region = set(rng.sample(range(n), 3))
        incident = set(rng.sample(range(n), 2))
        degree = 2 + trial % 2
        for boundary in (False, True):
            free = [e for e in universe if any(v in incident for v in e)
                    or (any if boundary else all)(v in region for v in e)]
            fixed = seed - set(free)
            feasible = False
            for mask in range(1 << len(free)):
                trial = fixed | {e for i, e in enumerate(free) if mask >> i & 1}
                adj = adjacent(n, trial)
                if min(map(len, adj)) >= degree and c4_free(adj):
                    feasible = True
                    break
            status, _, _, _ = repair(n, seed, region, degree, 10000, boundary, incident=incident)
            assert status is feasible
            counts[status] += 1
            tested += 1
    print(f"{tested} joint SAT masks agree with exhaustive enumeration: "
          f"{counts[True]} SAT, {counts[False]} UNSAT.")


def run(args):
    n, degree = 185, 12
    seed = load(args.checkpoint, n)
    adj = adjacent(n, seed)
    roots = {v for v, neighbors in enumerate(adj) if len(neighbors) < degree}
    hash_key = sha256(dumps(sorted(seed)).encode()).hexdigest()[:12]
    r1, r2, fringe = regions(adj, roots, args.seed)
    for label in args.sizes:
        if label == "roots":
            region = roots
        elif label == "r1":
            region = r1
        elif label == "r2":
            region = r2
        else:
            size = int(label)
            if not len(r1) <= size <= n:
                raise ValueError(f"Region size must be between radius one ({len(r1)}) and {n}")
            region = r1 | set(fringe[:size-len(r1)])
        tag = f"{hash_key}-{args.mode}-{label}-s{args.seed}"
        log = args.work / f"{tag}-b{args.budget}-t{args.seconds:g}.jsonl"
        if log.exists():
            continue
        record = {"checkpoint": args.checkpoint.name, "digest": hash_key, "mode": args.mode,
                  "label": label, "region": sorted(region), "radius1": len(r1), "radius2": len(r2),
                  "deficient": [[v, len(adj[v])] for v in sorted(roots)], "seed": args.seed,
                  "budget": args.budget, "seconds": args.seconds}
        print(dumps(record), flush=True)
        start = monotonic()
        status, edges, rounds, variables = repair(
            n, seed, region, degree, args.budget, args.mode == "boundary",
            incident=roots if args.mode == "joint" else (), seconds=args.seconds)
        record.update(result={True: "SAT", False: "UNSAT", None: "UNKNOWN"}[status],
                      rounds=rounds, variables=variables, elapsed=round(monotonic()-start, 2))
        if status is True:
            witness = args.work / f"{tag}.edges"
            witness.write_text("".join(f"{u} {v}\n" for u, v in sorted(edges)))
            assert min(map(len, adjacent(n, load(witness, n)))) >= degree
        pending = log.with_suffix(".tmp")
        pending.write_text(dumps(record) + "\n")
        pending.replace(log)
        print(dumps(record), flush=True)
        if status is True:
            break


if __name__ == "__main__":
    parser = ArgumentParser(description="Nested repair of all deficient vertices of an order-185 graph.")
    parser.add_argument("checkpoint", type=Path, nargs="?")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--mode", choices=("inside", "joint", "boundary"), default="joint")
    parser.add_argument("--sizes", nargs="+", default=["roots", "r1", "32", "48", "64"])
    parser.add_argument("--seed", type=int, default=185)
    parser.add_argument("--budget", type=int, default=100000)
    parser.add_argument("--seconds", type=float, default=30)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.verify:
        verify()
    else:
        if args.checkpoint is None or args.work is None or min(args.seconds, args.budget) <= 0:
            parser.error("checkpoint, work directory, and positive budgets required")
        run(args)
