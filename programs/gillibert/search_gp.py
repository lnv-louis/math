#!/usr/bin/env python3
"""Search spoke-rich Hamiltonian cycles in GP(m, k), with k^2 = -1 mod m."""

import argparse
import json
from random import Random


def parameters(lo, hi):
    for m in range(lo, hi):
        for k in range(2, m // 2 + 1):
            if (k * k + 1) % m == 0:
                yield m, k


def cells(m, k, x):
    return {x % m, (x + 1) % m, (x + k) % m, (x + k + 1) % m}


def cycle_count(m, k, squares):
    """Cycles of the 2-factor after switching every square, or None."""
    inner_cuts, outer_cuts = set(), set()
    for x in squares:
        inner_cuts |= {x % m, (x + 1) % m}
        outer_cuts |= {x % m, (x + k) % m}
    if len(inner_cuts) != 2 * len(squares) or len(outer_cuts) != 2 * len(squares):
        return None
    ends = inner_cuts | {(c + k) % m for c in inner_cuts}
    if len(ends) != 4 * len(squares) or ends != outer_cuts | {(c + 1) % m for c in outer_cuts}:
        return None

    def partner(e, step, cuts):
        p = e
        if e in cuts:
            while (p - step) % m not in cuts:
                p = (p - step) % m
        else:
            while p not in cuts:
                p = (p + step) % m
        return p

    inner = {e: partner(e, k, inner_cuts) for e in ends}
    outer = {e: partner(e, 1, outer_cuts) for e in ends}
    seen, count = set(), 0
    for e in ends:
        if e in seen:
            continue
        count += 1
        p = e
        while p not in seen:
            seen.add(p)
            seen.add(inner[p])
            p = outer[inner[p]]
    return count


def search(m, k, seed=0, iterations=200000):
    rng = Random(seed)
    size = -(-(2 * m - 1) // 12)
    while True:
        squares, used = [], set()
        for x in rng.sample(range(m), m):
            c = cells(m, k, x)
            if len(c) == 4 and not c & used:
                squares.append(x)
                used |= c
                if len(squares) == size:
                    break
        current = len(squares) == size and cycle_count(m, k, squares)
        if current:
            break
    for _ in range(iterations):
        if current == 1:
            return sorted(squares)
        i = rng.randrange(len(squares))
        rest = squares[:i] + squares[i + 1:]
        x = rng.randrange(m)
        used = set().union(*(cells(m, k, y) for y in rest)) if rest else set()
        c = cells(m, k, x)
        if len(c) < 4 or c & used:
            continue
        count = cycle_count(m, k, rest + [x])
        if count and (count <= current or rng.random() < 0.05):
            squares, current = rest + [x], count
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output")
    parser.add_argument("--min", type=int, default=31)
    parser.add_argument("--max", type=int, default=1000)
    args = parser.parse_args()
    with open(args.output, "w") as out:
        for m, k in parameters(args.min, args.max):
            squares = search(m, k)
            if squares is None:
                raise SystemExit(f"no certificate for GP({m},{k})")
            out.write(json.dumps({"m": m, "k": k, "squares": squares}) + "\n")
            out.flush()


if __name__ == "__main__":
    main()
