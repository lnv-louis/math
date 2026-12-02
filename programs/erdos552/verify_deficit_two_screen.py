from itertools import combinations, product
from math import isqrt
from pathlib import Path

from construction_screen import lower_bound
from verify_degree_six import witnesses
from verify_deletion_screen import host


ROOT = Path(__file__).parent


def min_degree(adj, removed):
    assert removed <= set(range(len(adj)))
    return min(len(row - removed) for i, row in enumerate(adj) if i not in removed)


def multiply8(x, y):
    p = 0
    while y:
        if y & 1:
            p ^= x
        x <<= 1
        if x & 8:
            x ^= 0b1011
        y >>= 1
    return p


def gamma8():
    points = [(x, y) for x, y in product(range(8), repeat=2) if x or y]
    adj = [{j for j, (a, b) in enumerate(points)
            if (x, y) != (a, b) and multiply8(x, b) ^ multiply8(y, a) == 1}
           for x, y in points]
    assert all(len(row) == 8 for row in adj)
    assert all(len(a & b) <= 1 for a, b in combinations(adj, 2))
    return adj


def retained_bounds():
    bounds = {n: lower_bound(n)[0] for n in range(1, 184)}
    for path in ("census.tsv", "late_windows.tsv"):
        for row in (ROOT / path).read_text().splitlines()[1:]:
            fields = row.split()
            n = int(fields[0])
            degree = int(fields[3 if path == "census.tsv" else 2])
            bounds[n] = max(bounds[n], degree)
    for n, edges in witnesses():
        degree = min(sum(v in edge for edge in edges) for v in range(n))
        bounds[n] = max(bounds[n], degree)
    adj = gamma8()
    for n in range(58, 61):
        degree = min_degree(adj, set(range(len(adj) - n)))
        assert degree >= 7
        bounds[n] = max(bounds[n], degree)
    for file in ("degree_ten_twelve.tsv", "deficit_two_witnesses.tsv"):
        for row in (ROOT / file).read_text().splitlines()[1:]:
            if file == "degree_ten_twelve.tsv":
                n, kind, q, _, indices = row.split()
            else:
                n, q, indices = row.split()
                kind = "gamma"
            n, q = int(n), int(q)
            adj = host(kind, q)
            removed = set() if indices == "-" else set(map(int, indices.split(",")))
            assert len(adj) - len(removed) == n
            bounds[n] = max(bounds[n], min_degree(adj, removed))
    assert bounds[144] >= 11
    assert all(degree >= isqrt(n) - 1 for n, degree in bounds.items())
    return bounds


if __name__ == "__main__":
    retained_bounds()
    print("N=144: Gamma_13 deletion has minimum degree at least 11.")
    print("N=1..183: checked coverage by lower bounds; every deficit is at most 1.")
