"""Check the two F4 size-tilt obstructions against exact union counts."""

from collections import Counter
from fractions import Fraction
from math import comb, fsum, log, log1p


def size_histograms(family: set[int]) -> tuple[Counter[int], Counter[int]]:
    counts = Counter(a | b for a in family for b in family)
    assert counts.keys() == family
    unions: Counter[int] = Counter()
    for a, count in counts.items():
        unions[a.bit_count()] += count
    return Counter(a.bit_count() for a in family), unions


def repeated_cube(n: int) -> tuple[Counter[int], Counter[int]]:
    m = n * n
    rows: Counter[int] = Counter()
    unions: Counter[int] = Counter()
    for j in range(n):
        rows[j] += comb(n - 1, j)
        rows[m + j] += comb(n - 1, j)
        unions[j] += comb(n - 1, j) * 3**j
        unions[m + j] += comb(n - 1, j) * 3 ** (j + 1)
    return rows, unions


def cube_chain(n: int) -> tuple[Counter[int], Counter[int]]:
    b = 1 << n
    rows = Counter({j: comb(n, j) for j in range(n + 1)})
    unions = Counter({j: comb(n, j) * 3**j for j in range(n + 1)})
    for j in range(1, n * n + 1):
        rows[n + j] = 1
        unions[n + j] = 2 * (b + j) - 1
    return rows, unions


def profile_counts(family: set[int], width: int) -> Counter[tuple[int, ...]]:
    return Counter(tuple(a for a in sorted(family) if a & (1 << i)) for i in range(width))


def mean_size(sizes: Counter[int]) -> Fraction:
    return Fraction(sum(size * count for size, count in sizes.items()), sum(sizes.values()))


def h(p: float) -> float:
    return -p * log(p) - (1 - p) * log1p(-p)


def main() -> None:
    for n in range(2, 7):
        b, m = 1 << n, n * n
        repeated = {a << m | block for a in range(b // 2) for block in (0, (1 << m) - 1)}
        chain = set(range(b)) | {(1 << (n + j)) - 1 for j in range(1, m + 1)}
        assert size_histograms(repeated) == repeated_cube(n)
        assert size_histograms(chain) == cube_chain(n)
        repeats = profile_counts(repeated, n - 1 + m)
        assert max(repeats.values()) == m
        assert {len(profile) for profile in repeats} == {b // 2}
        chain_profiles = profile_counts(chain, n + m)
        assert set(chain_profiles.values()) == {1}
        assert max(map(len, chain_profiles)) == b // 2 + m
    print("F4 exact checks: both constructions, n = 2..6")

    print(" n   repeated_bound   chain_bound    chain_gap/lnN")
    for n in (8, 16, 32, 64):
        m, b = n * n, 1 << n
        rows, unions = cube_chain(n)
        N = b + m
        mu, eta = mean_size(rows), mean_size(unions)
        repeated_bound = log(2) * (m + n - 1) / (m - n + 1)
        chain_bound = log(N) * float((eta - mu) / (n + m - mu))
        # A cube row of size j has multiplicity 3**j; each tail size has one row.
        cube_mass = (b / N) ** 2
        chain_entropy = cube_mass * (n * h(0.75) - log(cube_mass)) - fsum(
            (u / N**2) * log(u / N**2) for s, u in unions.items() if s > n
        )
        print(f"{n:2d} {repeated_bound:16.6f} {chain_bound:13.6f} {1-chain_entropy/log(N):16.6f}")


if __name__ == "__main__":
    main()
