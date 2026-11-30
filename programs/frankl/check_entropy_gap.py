"""Check the F4 size-tilt obstructions and the trace certificate."""

from collections import Counter
from fractions import Fraction
from math import comb, fsum, log, log1p, prod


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


def check_low_frequency_family(
    family: set[int], rows: range, counts: dict[int, int]
) -> int:
    n = len(family)
    blocks: dict[frozenset[int], int] = {}
    for i, count in counts.items():
        if count:
            profile = frozenset(a for a in family if a & i)
            blocks[profile] = blocks.get(profile, 0) | i
    cube = {0}
    for block in blocks.values():
        cube |= {a | block for a in cube}
    assert family == cube, f"Non-block-cube low-frequency family: {sorted(family)}"

    support = sum(blocks.values())
    best = Fraction(0)
    for s in rows:
        if s & ~support:
            continue
        selected = [c for i, c in counts.items() if s & i]
        moment = sum(Fraction(4, 3) ** (a & s).bit_count() for a in family) / n
        product_moment = prod(1 + Fraction(c, 3 * n) for c in selected)
        if moment == product_moment:
            best = max(best, Fraction(sum(selected), n))
    assert best == Fraction(len(blocks), 2)
    return n


def check_trace_certificate() -> None:
    width = 4
    rows = range(1 << width)
    checked = 0
    low_frequency = 0
    low_frequency_families: Counter[int] = Counter()
    for mask in range(1, 1 << len(rows)):
        family = {a for a in rows if mask >> a & 1}
        unions = Counter(a | b for a in family for b in family)
        if unions.keys() != family:
            continue
        n = len(family)
        counts_by_coordinate = {1 << i: sum(a >> i & 1 for a in family) for i in range(width)}
        if all(2 * c <= n for c in counts_by_coordinate.values()):
            low_frequency_families[check_low_frequency_family(family, rows, counts_by_coordinate)] += 1
        gap = log(n) + fsum((c / n**2) * log(c / n**2) for c in unions.values())
        for s in rows:
            fibers = Counter(a & s for a in family)
            reference = {
                a: Fraction(3 ** (a & s).bit_count(), 4 ** s.bit_count() * fibers[a & s])
                for a in family
            }
            support_mass = Fraction(sum(3 ** b.bit_count() for b in fibers), 4 ** s.bit_count())
            assert sum(reference.values()) == support_mass <= 1
            selected = [1 << i for i in range(width) if s >> i & 1]
            counts = [counts_by_coordinate[i] for i in selected]
            union_size = sum(c * (a & s).bit_count() for a, c in unions.items())
            assert union_size == sum(2 * n * c - c**2 for c in counts)
            penalty = fsum(c / n**2 * log(fibers[a & s]) for a, c in unions.items())
            score = log(n) - penalty + union_size / n**2 * log(3) - s.bit_count() * log(4)
            assert abs(score - (log(n) + fsum(
                c / n**2 * log(reference[a]) for a, c in unions.items()
            ))) < 1e-12
            assert score <= gap + 1e-12
            realized_score = score - log(support_mass)
            assert score <= realized_score + 1e-12
            assert realized_score <= gap + 1e-12
            if all(2 * c <= n for c in counts):
                moment = sum(c * Fraction(4, 3) ** b.bit_count() for b, c in fibers.items()) / n
                product_moment = prod(1 + Fraction(c, 3 * n) for c in counts)
                log_k = log(moment / product_moment)
                moment_score = union_size / n**2 * log(4 / 3) - log(moment)
                assert sum(counts) / (15 * n) - log_k <= moment_score + 1e-12
                assert moment_score <= gap + 1e-12
                low_frequency += 1
            checked += 1
    print(f"F4 trace checks: {checked:,} closed-family/trace pairs on four coordinates")
    print(f"F4 product-moment checks: {low_frequency:,} traces with all selected frequencies ≤ 1/2")
    assert low_frequency_families == {1: 1, 2: 15, 4: 25, 8: 10, 16: 1}
    print(f"F4 low-frequency census: {low_frequency_families.total()} block cubes; "
          f"counts by N: {dict(sorted(low_frequency_families.items()))}")
    print(f"  Best Σp/ln N with K = 1 for every N > 1: 1/(2 ln 2) = {1 / (2 * log(2)):.6f}")


def check_sparse_noninjective_traces() -> None:
    for n in range(2, 8):
        for r in range(1, n):
            for k in range(1, r + 1):
                # The first k selected axes have an extra coordinate in the trace.
                def row(a: int) -> int:
                    return a | ((a & ((1 << k) - 1)) << n)

                selected = ((1 << r) - 1) | (((1 << k) - 1) << n)
                fibers = Counter(row(a) & selected for a in range(1 << n))
                assert len(fibers) == 1 << r and set(fibers.values()) == {1 << (n - r)}
                moment = sum(c * Fraction(4, 3) ** b.bit_count() for b, c in fibers.items()) / (1 << n)
                assert moment / Fraction(7, 6) ** (r + k) == Fraction(50, 49) ** k
                # Weight the original selected axes by ln 3 and the copies by zero.
                assert sum(3 ** (b & ((1 << r) - 1)).bit_count() for b in fibers) == 4**r
    # For n=20d, r=18d, k=d, both normalized hypotheses reduce to d=1.
    assert 19 / 2 >= 12 * log(2)
    assert Fraction(50, 49) ** 500 <= 2**20
    # With k=r, even the optimized full-cube tilt has negative score.
    assert log(2) - 2 * h(0.75) < 0 < log(2) - h(0.75)
    print("F4 sparse non-injective traces: exact fiber/partition/moment formulas and scaling thresholds")


def chain_trace_certificate(n: int) -> float:
    b, k = 1 << n, n * n
    p = Fraction(b // 2 + k, b + k)
    top_mass = 1 - Fraction(b, b + k) ** 2 * (1 - Fraction(3, 4) ** n)
    return log(b + k) - float(top_mass) * log(1 + k) + n * (
        float(2 * p - p * p) * log(3) - log(4)
    )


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
        selected = b - 1
        chain_unions = Counter(a | c for a in chain for c in chain)
        assert Fraction(sum(k for a, k in chain_unions.items() if a & selected == selected),
                        len(chain) ** 2) == (
            1 - Fraction(b, b + m) ** 2 * (1 - Fraction(3, 4) ** n)
        )
        repeated_unions = Counter(a | c for a in repeated for c in repeated)
        selected = ((b // 2 - 1) << m) | 1
        assert len({a & selected for a in repeated}) == len(repeated)
        assert Fraction(sum(k * (a & selected).bit_count()
                            for a, k in repeated_unions.items()), b**2) == Fraction(3 * n, 4)
    # e < 3 suffices to certify failure of the original moment test at n = 4.
    assert ((1 + Fraction(3, 2) ** 16) / 2 * Fraction(5, 4) ** 3) ** 4 > 3**19
    print("F4 exact checks: both constructions, n = 2..6")

    check_trace_certificate()
    check_sparse_noninjective_traces()
    print(" n   repeated_bound   chain_bound    chain_gap/lnN   chain_trace/lnN")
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
        print(f"{n:2d} {repeated_bound:16.6f} {chain_bound:13.6f} "
              f"{1-chain_entropy/log(N):16.6f} {chain_trace_certificate(n)/log(N):16.6f}")


if __name__ == "__main__":
    main()
