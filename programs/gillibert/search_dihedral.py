#!/usr/bin/env python3
"""Search and exactly check fair path families for small dihedral Cayley graphs."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random

from check_census import connected, counts_for_path, edge, neighbors, verify


def subsets(items, maximum=None):
    bound = len(items) if maximum is None else min(maximum, len(items))
    return [s for k in range(bound + 1) for s in combinations(items, k)]


def representatives(n, max_degree=None):
    units = [u for u in range(n) if gcd(u, n) == 1]
    seen = set()
    max_degree = 2 * n - 1 if max_degree is None else max_degree
    reflection_sets = subsets(range(n), max_degree)[1:]
    for r in subsets(range(1, n // 2 + 1), max_degree // 2):
        room = max_degree - 2 * len(r) + (n % 2 == 0 and n // 2 in r)
        for f in reflection_sets:
            if len(f) > room:
                break
            if (r, f) in seen:
                continue
            orbit = set()
            for u in units:
                ru = tuple(sorted(min(u * d % n, -u * d % n) for d in r))
                orbit.update((ru, tuple(sorted((u * a + b) % n for a in f)))
                             for b in range(n))
            seen.update(orbit)
            if gcd(n, *r, *(a - f[0] for a in f)) == 1:
                yield r, f, len(orbit)


def graph(n, r, f):
    colors = {}
    for i, d in enumerate(r):
        for layer in (0, n):
            for x in range(n):
                colors[edge(layer + x, layer + (x + d) % n)] = i
    for i, a in enumerate(f, len(r)):
        for x in range(n):
            colors[edge(x, n + (x + a) % n)] = i
    return colors


def sample(adj, colors, bias, rng, limit):
    path = [0]

    def visit(mask):
        nonlocal limit
        if not mask:
            return True
        if limit == 0:
            return False
        limit -= 1
        u = path[-1]
        choices = [v for v in adj[u] if mask >> v & 1]
        choices.sort(key=lambda v: rng.random() + bias[colors[edge(u, v)]], reverse=True)
        for v in choices:
            path.append(v)
            if visit(mask ^ (1 << v)):
                return True
            path.pop()
        return False

    return path if visit((1 << len(adj)) - 2) else None


def family(n, colors, attempts, key):
    from scipy.optimize import linprog

    sizes = [0] * (1 + max(colors.values()))
    for i in colors.values():
        sizes[i] += 1
    target = [Fraction((2 * n - 1) * size, len(colors)) for size in sizes]
    adj = neighbors(2 * n, colors)
    rng = Random(repr(key))
    profiles = {}
    for j in range(attempts):
        if j % 3 == 0:
            bias = [rng.uniform(-1, 1) for _ in sizes]
        else:
            i = (j // 3) % len(sizes)
            bias = [0.0] * len(sizes)
            bias[i] = (1.25, -1.25)[j % 3 - 1]
        p = sample(adj, colors, bias, rng, 10_000)
        if p is None:
            continue
        v = tuple(counts_for_path(2 * n, colors, len(sizes), p))
        if v == tuple(target):
            return [(1, p)]
        if v in profiles:
            continue
        profiles[v] = p
        if any(not min(w[k] for w in profiles) <= x <= max(w[k] for w in profiles)
               for k, x in enumerate(target)):
            continue
        result = linprog([0] * len(profiles), A_eq=list(zip(*profiles)),
                         b_eq=[float(t) for t in target], method="highs-ds")
        if not result.success:
            continue
        ws = [Fraction(float(w)).limit_denominator(1_000_000) for w in result.x]
        if any(w < 0 for w in ws) or any(
                sum(w * v[k] for w, v in zip(ws, profiles)) != t
                for k, t in enumerate(target)):
            continue
        scale = lcm(*(w.denominator for w in ws))
        return [(int(w * scale), p) for w, p in zip(ws, profiles.values()) if w]
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min", type=int, default=4)
    parser.add_argument("--max", type=int, default=12)
    parser.add_argument("--attempts", type=int, default=144)
    args = parser.parse_args()
    for n in range(args.min, args.max + 1):
        if all(n % d for d in range(2, n)):
            continue
        shift = [(u // n) * n + (u + 1) % n for u in range(2 * n)]
        flip = [(1 - u // n) * n + (-u) % n for u in range(2 * n)]
        by_status = defaultdict(lambda: [0, 0])
        for r, f, multiplicity in representatives(n):
            colors = graph(n, r, f)
            if not connected(2 * n, colors):
                raise ValueError((n, r, f, "connectivity criterion"))
            paths = family(n, colors, args.attempts, (n, r, f))
            status = paths is not None
            if paths:
                verify(2 * n, set(colors), {"generators": [shift, flip], "paths": paths})
            else:
                print("unresolved", n, r, f, flush=True)
            by_status[status][0] += 1
            by_status[status][1] += multiplicity
        print(n, "certified (representatives, generator sets):", by_status[True],
              "unresolved:", by_status[False], flush=True)


if __name__ == "__main__":
    main()
