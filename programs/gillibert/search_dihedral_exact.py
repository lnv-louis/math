#!/usr/bin/env python3
"""Uncapped exact search for fair dihedral Hamiltonian path mixtures."""

import argparse
from collections import Counter
from contextlib import nullcontext
import ctypes
from fractions import Fraction
from itertools import accumulate
import json
from math import gcd, lcm
from pathlib import Path
from random import Random

from check_census import edge, require, verify
from search_dihedral import graph, representatives


def paper_covered(n, r, f):
    if len(f) == 1 or all((n // gcd(n, d)) % 2 for d in r):
        return True
    q = gcd(n, *(a - f[0] for a in f))
    return gcd(n, *r) == 1 and all(gcd(d, q) == 1 for d in r)


def check_record(n, r, f, paths):
    shift = [(u // n) * n + (u + 1) % n for u in range(2 * n)]
    flip = [(1 - u // n) * n + (-u) % n for u in range(2 * n)]
    return verify(2 * n, set(graph(n, r, f)),
                  {"generators": [shift, flip], "paths": paths})


def load_oracle(path):
    oracle = ctypes.CDLL(str(path.resolve())).path_with_profile
    ints = ctypes.POINTER(ctypes.c_int)
    oracle.argtypes = [ctypes.c_int, ctypes.c_int, ints, ints, ints, ctypes.c_uint64,
                       ctypes.c_uint32]
    oracle.restype = ctypes.c_int
    return oracle


def rounded_profiles(m, sizes):
    degree = sum(sizes)
    blocks = [0, *accumulate(m * s for s in sizes)]
    residues = sorted({(-t) % degree for t in blocks} | {degree})
    for lo, hi in zip(residues, residues[1:]):
        thresholds = [(t + lo) // degree for t in blocks]
        yield tuple(b - a for a, b in zip(thresholds, thresholds[1:])), hi - lo


def compositions(total, bounds):
    lower = list(accumulate((a for a, _ in reversed(bounds)), initial=0))[::-1]
    upper = list(accumulate((b for _, b in reversed(bounds)), initial=0))[::-1]

    def visit(i, remaining, prefix):
        if i == len(bounds):
            if remaining == 0:
                yield prefix
            return
        a, b = bounds[i]
        for x in range(max(a, remaining - upper[i + 1]),
                       min(b, remaining - lower[i + 1]) + 1):
            yield from visit(i + 1, remaining - x, (*prefix, x))

    yield from visit(0, total, ())


def exact_mixture(target, profiles):
    """Phase I simplex: minimize the sum of artificial slacks in Ax = target."""
    k = len(target)
    cols = [tuple(int(i == j) for j in range(k)) for i in range(k)] + list(profiles)
    basis = list(range(k))
    # Each row holds the right-hand side and a row of the inverse basis.
    rows = [[Fraction(t), *map(Fraction, c)] for t, c in zip(target, cols[:k])]

    while True:
        dual = tuple(sum(row[j] for i, row in zip(basis, rows) if i < k)
                     for j in range(1, k + 1))
        if not sum(w * t for w, t in zip(dual, target)):
            weights = {cols[i]: row[0] for i, row in zip(basis, rows) if i >= k and row[0]}
            scale = lcm(*(w.denominator for w in weights.values()))
            return [(int(w * scale), profiles[c]) for c, w in weights.items()], None
        entering = next((i for i, col in enumerate(cols)
                         if sum(a * b for a, b in zip(dual, col)) > (i < k)), None)
        if entering is None:
            return None, dual
        col = cols[entering]
        factors = [sum(a * b for a, b in zip(row[1:], col)) for row in rows]
        # Bland's pivot rule prevents cycling.
        leaving = min((i for i, f in enumerate(factors) if f > 0),
                      key=lambda i: (rows[i][0] / factors[i], basis[i]))
        basis[leaving] = entering
        pivot = [x / factors[leaving] for x in rows[leaving]]
        rows = [pivot if i == leaving else [a - f * b for a, b in zip(row, pivot)]
                for i, (f, row) in enumerate(zip(factors, rows))]


def exact_path_family(N, colors, oracle, budgets=(2_000, 0), revisit=True):
    require(2 <= N <= 64, "the profile oracle uses 64-bit vertex masks")
    counts = Counter(colors.values())
    sizes = [counts[i] for i in range(len(counts))]
    k = len(sizes)
    matrix = (ctypes.c_int * (N * N))(
        *(colors.get(edge(u, v), -1) for u in range(N) for v in range(N)))
    output = (ctypes.c_int * N)()
    checked = set()
    paths = {}
    rng = Random(repr(sorted(colors.items())))

    def find(profile, budget=0):
        result = oracle(N, k, matrix, (ctypes.c_int * k)(*profile), output, budget,
                        rng.getrandbits(32))
        if result != -1:
            checked.add(profile)
        if result == 1:
            paths[profile] = list(output)

    target = [Fraction((N - 1) * s, len(colors)) for s in sizes]
    caps = [min(s, N - 1) for s in sizes]
    indices = list(range(k))
    for _ in range(12):
        order = sorted(range(k), key=indices.__getitem__)
        permuted_sizes = [sizes[i] for i in order]
        rounded = [(tuple(p[i] for i in indices), w)
                   for p, w in rounded_profiles(N - 1, permuted_sizes)]
        for profile, _ in rounded:
            if profile not in checked:
                find(profile, 20_000)
        if all(profile in paths for profile, _ in rounded):
            return [(w, paths[p]) for p, w in rounded], None
        mix, _ = exact_mixture(target, paths)
        if mix is not None:
            return mix, None
        rng.shuffle(indices)

    mix, dual = exact_mixture(target, paths)
    for budget in budgets:
        for radius in range(1, (3 if budget else N)):
            bounds = [(max(0, -(-t.numerator // t.denominator) - radius),
                       min(cap, t.numerator // t.denominator + radius))
                      for t, cap in zip(target, caps)]
            tried = 0
            for profile in compositions(N - 1, bounds):
                if profile in checked or sum(w * x for w, x in zip(dual, profile)) <= 0:
                    continue
                find(profile, budget)
                if profile in paths:
                    mix, dual = exact_mixture(target, paths)
                    if mix is not None:
                        return mix, None
                tried += 1
                if budget and tried == 128:
                    break
    # Revisit profiles skipped under previous separating vectors.
    while revisit:
        candidate = next((p for p in compositions(N - 1, bounds)
                          if p not in checked and
                          sum(w * x for w, x in zip(dual, p)) > 0), None)
        if candidate is None:
            return None, dual
        find(candidate)
        if candidate in paths:
            mix, dual = exact_mixture(target, paths)
            if mix is not None:
                return mix, None
    return None, dual


def exact_family(n, colors, oracle):
    return exact_path_family(2 * n, colors, oracle)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--search", type=Path, help="compiled profile oracle")
    mode.add_argument("--check", type=Path, help="verify a JSONL certificate without the oracle")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--max-degree", type=int, help="restrict the census to low degrees")
    args = parser.parse_args()
    if args.search and not args.output:
        parser.error("--search requires --output")
    if not 2 <= args.n <= 32:
        parser.error("rotation order must be between 2 and 32")

    n = args.n
    stats = Counter()
    records = {}
    if args.check:
        for line in args.check.read_text().splitlines():
            obj = json.loads(line)
            key = tuple(obj["r"]), tuple(obj["f"])
            require(key not in records, f"duplicate certificate: {key}")
            records[key] = obj["paths"]
    oracle = load_oracle(args.search) if args.search else None
    with args.output.open("w") if args.search else nullcontext() as out:
        for r, f, multiplicity in representatives(n, args.max_degree):
            stats["representatives"] += 1
            stats["generator sets"] += multiplicity
            if paper_covered(n, r, f):
                stats["G5/G6"] += 1
                continue
            if args.check:
                require((r, f) in records, f"missing certificate: {(r, f)}")
                paths = records.pop((r, f))
            else:
                paths, dual = exact_family(n, graph(n, r, f), oracle)
                if paths is None:
                    scale = lcm(*(w.denominator for w in dual))
                    raise ValueError(f"refutation: {(n, r, f)}, separator "
                                     f"{tuple(int(scale * w) for w in dual)}")
            check_record(n, r, f, paths)
            if args.search:
                print(json.dumps({"r": r, "f": f, "paths": paths}, separators=(",", ":")),
                      file=out, flush=True)
            stats["exact certificates"] += 1
    require(not records, f"{len(records)} unexpected certificates")
    print(f"rotation order {n}:", ", ".join(f"{k}={v}" for k, v in stats.items()))


if __name__ == "__main__":
    main()
