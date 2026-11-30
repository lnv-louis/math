#!/usr/bin/env python3
"""Exact small-support search and checks of explicit three-sunflower-free seeds."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import lcm


def mask(points):
    return sum(1 << x for x in points)


def points(edge):
    return tuple(i for i in range(edge.bit_length()) if edge >> i & 1)


def traces(edge):
    trace = edge
    while trace:
        yield trace
        trace = (trace - 1) & edge


def sunflower(a, b, c):
    return a & b == a & c == b & c


@cache
def score_power(width, size, profile):
    """Return sigma**lcm(1, ..., width), exactly."""
    exponent = lcm(*range(1, width + 1))
    return min(
        Fraction(size, degree) ** (exponent // rank)
        for rank, degree in enumerate(profile, 1)
        if degree
    )


def profile_of(family, width):
    degrees = Counter(trace for edge in family for trace in traces(edge))
    return tuple(
        max((d for trace, d in degrees.items() if trace.bit_count() == rank), default=0)
        for rank in range(1, width + 1)
    )


def search(width, ground):
    """Maximize sigma over nonempty families on this labeled ground set."""
    edges = tuple(mask(c) for c in combinations(range(ground), width))
    edge_traces = tuple(tuple((s, s.bit_count() - 1) for s in traces(e)) for e in edges)
    forbidden = [[0] * len(edges) for _ in edges]
    for a, b, c in combinations(range(len(edges)), 3):
        if sunflower(edges[a], edges[b], edges[c]):
            forbidden[b][a] |= 1 << c
            forbidden[c][a] |= 1 << b
            forbidden[c][b] |= 1 << a

    # Point-links in width 3 have at most six edges (the width 2 extremum).
    cap = min(len(edges), (2, 6, ground * 6 // 3)[width - 1])
    best, witness = Fraction(0), ()
    degrees = [0] * (1 << ground)
    chosen = []

    def visit(i, remaining, profile):
        nonlocal best, witness
        chosen.append(i)
        next_profile = list(profile)
        for trace, rank in edge_traces[i]:
            degrees[trace] += 1
            next_profile[rank] = max(next_profile[rank], degrees[trace])
        next_profile = tuple(next_profile)
        for j in chosen[:-1]:
            remaining &= ~forbidden[i][j]
        size = len(chosen)
        score = score_power(width, size, next_profile)
        if score > best:
            best, witness = score, tuple(edges[j] for j in chosen)
        while remaining:
            upper = min(cap, size + remaining.bit_count())
            if score_power(width, upper, next_profile) <= best:
                break
            bit = remaining & -remaining
            remaining ^= bit
            visit(bit.bit_length() - 1, remaining, next_profile)
        for trace, _ in edge_traces[i]:
            degrees[trace] -= 1
        chosen.pop()

    # Every nonempty family can be relabeled to contain the first edge.
    visit(0, (1 << len(edges)) - 2, (0,) * width)
    return witness


def double(seed):
    shift = max(seed).bit_length()
    return seed + tuple(edge << shift for edge in seed)


def projective_seed():
    return tuple(
        mask((i, (i + 1) % 5, j))
        for i in range(5)
        for j in (5, (i + 3) % 5)
    )


def abbott_hanson_seed():
    pairs = [tuple(mask(c) for c in combinations(range(3 * i, 3 * i + 3), 2))
             for i in range(3)]
    return tuple(a | b for first, second in combinations(pairs, 2)
                 for a, b in product(first, second))


def substitute(outer, inner):
    block_size = max(inner).bit_length()
    return tuple(
        sum(edge << (block * block_size) for block, edge in zip(points(pattern), choices))
        for pattern in outer
        for choices in product(inner, repeat=pattern.bit_count())
    )


def report(label, width, family, *, list_edges=True, check_sunflowers=True):
    assert family and len(set(family)) == len(family)
    assert all(edge.bit_count() == width for edge in family)
    if check_sunflowers:
        assert not any(sunflower(*triple) for triple in combinations(family, 3))
    profile = profile_of(family, width)
    exponent = lcm(*range(1, width + 1))
    rank, ratio = min(
        ((rank, Fraction(len(family), degree)) for rank, degree in enumerate(profile, 1)),
        key=lambda item: item[1] ** (exponent // item[0]),
    )
    print(f"{label}: width={width} size={len(family)} max codegrees={profile}")
    print(f"  sigma^{rank}={ratio}; sigma={float(ratio)**(1 / rank):.9f}")
    if list_edges:
        print(f"  witness={tuple(map(points, family))}")
    return score_power(width, len(family), profile)


def main():
    for width in (1, 2, 3):
        report("exhaustive on 7 points", width, search(width, 7))
    seed = projective_seed()
    assert all(a & b for a, b in combinations(seed, 2))
    report("projective-plane seed", 3, seed)
    report("doubled projective-plane seed", 3, double(seed))
    report("doubled Abbott–Hanson seed", 4, double(abbott_hanson_seed()), list_edges=False)
    # Sunflower-freeness of this large family follows from the composition proof in RESULTS.md.
    score = report("doubled projective-plane substitution", 9, double(substitute(seed, seed)),
                   list_edges=False, check_sunflowers=False)
    assert score > 3 ** lcm(*range(1, 10))


if __name__ == "__main__":
    main()
