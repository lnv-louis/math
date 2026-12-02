from argparse import ArgumentParser
from functools import cache
from itertools import combinations, groupby, product
from math import isqrt

from construction_screen import families, is_prime_power
from sidon_screen import verify_witnesses
from verify_above_polarity import noncyclic184, repair_bounds
from verify_deficit_two_screen import gamma8, min_degree, retained_bounds
from verify_deletion_screen import host


@cache
def deletion_intervals(d, q):
    target = d - 1
    intervals = []
    seeds = [(order, degree) for order, degree, _ in families(q)]
    s = isqrt(q)
    if s*s == q and s <= 3:
        # Removing the full absolute unital loses s+1 neighbors per survivor.
        unital_order = q*q + q - s**3
        seeds.append((unital_order, q - s))
        if q - s >= target:
            intervals.append((unital_order, q*q + q + 1))
    for order, degree in seeds:
        while degree >= target:
            intervals.append((order - (degree - target), order))
            order -= degree + 1
            degree -= 1

    # Delete an absolute point and a subset of its neighbors.
    intervals.append((q*q, q*q+q+1))
    # Delete points on radial lines of the affine host.
    degree = q - (q % 2)
    lines = min(q + 1, degree - target)
    if lines >= 0:
        intervals.append((q*q - 1 - lines*(q - 1), q*q - 1))
    return intervals


def covered(n):
    d = isqrt(n)
    return any(lo <= n <= hi
               for q in range(d, d + 6) if is_prime_power(q)
               for lo, hi in deletion_intervals(d, q))


def check_deletions():
    for q in (3, 5, 7, 8):
        adj = gamma8() if q == 8 else host("gamma", q)
        points = [(x, y) for x, y in product(range(q), repeat=2) if x or y]
        degree = q - q % 2
        for lines in (1, 2):
            removed = {i for i, point in enumerate(points)
                       if (point[0] == 0 or (lines == 2 and point[1] == 0))}
            assert len(removed) == lines * (q - 1)
            assert min_degree(adj, removed) >= degree - lines
    for q in (3, 4, 5, 7):
        adj = host("polarity", q)
        v = next(v for v, row in enumerate(adj) if len(row) == q)
        for i in range(q + 1):
            removed = {v, *sorted(adj[v])[:i]}
            assert min_degree(adj, removed) >= q - 1

    for q in (5, 7):
        adj = host("gamma", q)
        vertices = set(range(len(adj)))
        order, degree = len(vertices), q - 1
        for _ in range(2):
            v = next(v for v in vertices if len(adj[v] & vertices) == degree)
            vertices -= {v} | adj[v]
            order -= degree + 1
            degree -= 1
            assert len(vertices) == order
            assert min_degree(adj, set(range(len(adj))) - vertices) >= degree


def runs(numbers):
    for _, group in groupby(enumerate(numbers), key=lambda pair: pair[1] - pair[0]):
        block = [n for _, n in group]
        yield str(block[0]) if len(block) == 1 else f"{block[0]}–{block[-1]}"


def baseline_uncovered(limit):
    retained = retained_bounds()
    retained[184] = min(map(len, noncyclic184()))
    retained.update({n: degree for n, degree in repair_bounds().items()
                     if degree >= isqrt(n) - 1})
    return [n for n in range(1, limit+1) if n not in retained and not covered(n)]


if __name__ == "__main__":
    parser = ArgumentParser(description="List orders not covered by deficit-two constructions.")
    parser.add_argument("--limit", type=int, default=3000)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("--limit must be positive")
    check_deletions()
    print("Checked radial-line, absolute-point, and closed-neighborhood deletions on small hosts.")
    sidon = verify_witnesses()
    survivors = [n for n in baseline_uncovered(args.limit) if n not in sidon]
    print(f"N=1..{args.limit}: {len(survivors)} uncovered orders in this construction screen.")
    print(", ".join(runs(survivors)))
