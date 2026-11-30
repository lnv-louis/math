"""Compute independent and inverse-multiplicity global couplings on union-closed families.

Tests Attack Line F3:
1. Exhaustive census over all labeled union-closed families with N >= 2 on n = 4 points.
2. Exact checks on powersets P([n]), chains C_N, P([n]) + C_K hybrids, and F1/F2 witnesses.
3. Seeded random search on n = 5, 6, 7 for low-frequency families with small entropy gap.
"""

from __future__ import annotations

import math
import random


def union_table(fam: list[int]) -> tuple[list[list[int]], list[int]]:
    n_sets = len(fam)
    idx = {s: i for i, s in enumerate(fam)}
    table = [[0] * n_sets for _ in range(n_sets)]
    mult = [0] * n_sets
    for i, a in enumerate(fam):
        row = table[i]
        for j, b in enumerate(fam):
            u = idx[a | b]
            row[j] = u
            mult[u] += 1
    return table, mult


def max_frequency(fam: list[int], n: int) -> float:
    n_sets = len(fam)
    best = 0
    for bit in range(n):
        cnt = sum(1 for s in fam if (s >> bit) & 1)
        if cnt > best:
            best = cnt
    return best / n_sets


def analyze_family(fam: list[int], n: int) -> dict[str, float]:
    n_sets = len(fam)
    table, mult = union_table(fam)
    p = max_frequency(fam, n)

    inv_n2 = 1.0 / (n_sets * n_sets)
    nu0 = [r * inv_n2 for r in mult]
    h0 = -sum(x * math.log(x) for x in nu0)
    ln_n = math.log(n_sets)

    log_r = [math.log(r) for r in mult]
    row_means = [sum(log_r[u] for u in table[i]) / n_sets for i in range(n_sets)]
    tot_mean = sum(row_means) / n_sets
    v_sum = 0.0
    for i in range(n_sets):
        rm = row_means[i]
        row = table[i]
        for j in range(n_sets):
            val = log_r[row[j]] - rm - row_means[j] + tot_mean
            v_sum += val * val
    var_r = v_sum * inv_n2

    # Symmetric Sinkhorn scaling for P_*(A, B) = a(A) a(B) / r(A u B) with marginals 1/N.
    inv_r = [1.0 / r for r in mult]
    a = [1.0 / math.sqrt(n_sets)] * n_sets
    target = 1.0 / n_sets
    for _ in range(300):
        ka = [sum(inv_r[u] * a[j] for j, u in enumerate(table[i])) for i in range(n_sets)]
        if max(abs(a[i] * ka[i] - target) for i in range(n_sets)) < 1e-12:
            break
        a = [math.sqrt(a[i] * target / ka[i]) for i in range(n_sets)]

    nu_star = [0.0] * n_sets
    for i in range(n_sets):
        ai = a[i]
        row = table[i]
        for j in range(n_sets):
            u = row[j]
            nu_star[u] += ai * a[j] * inv_r[u]
    h_star = -sum(x * math.log(x) for x in nu_star if x > 0.0)

    gain = h_star - h0
    gap = ln_n - h0
    return {
        "N": float(n_sets),
        "p": p,
        "lnN": ln_n,
        "H0": h0,
        "H_star": h_star,
        "gain": gain,
        "gap": gap,
        "gain_over_lnN": gain / ln_n,
        "gap_over_lnN": gap / ln_n,
        "gain_over_gap": gain / gap if gap > 1e-15 else 0.0,
        "V": var_r,
        "jiang_boost": var_r / (16.0 * ln_n * ln_n),
    }


def enumerate_union_closed(n: int) -> list[list[int]]:
    results: list[list[int]] = []

    def dfs(fam_list: list[int], fam_mask: int, cur: int) -> None:
        if cur < 0:
            if len(fam_list) >= 2:
                results.append(list(fam_list))
            return
        dfs(fam_list, fam_mask, cur - 1)
        for y in fam_list:
            u = cur | y
            if u != cur and not ((fam_mask >> u) & 1):
                return
        fam_list.append(cur)
        dfs(fam_list, fam_mask | (1 << cur), cur - 1)
        fam_list.pop()

    dfs([], 0, (1 << n) - 1)
    return results


def union_closure(gens: list[int]) -> list[int]:
    fam = set(gens)
    while True:
        new = set(fam)
        for a in fam:
            for b in fam:
                new.add(a | b)
        if len(new) == len(fam):
            return sorted(fam)
        fam = new


def main() -> None:
    print("=== Structured families ===")
    header = (
        f"{'Family':<22} {'N':>4} {'p':>6} {'H0/lnN':>7} {'H*/lnN':>7} "
        f"{'gain/lnN':>9} {'gap/lnN':>9} {'gain/gap':>9} {'V/(16ln2N)':>11}"
    )
    print(header)
    print("-" * len(header))

    def show(name: str, fam: list[int], n: int) -> dict[str, float]:
        m = analyze_family(fam, n)
        print(
            f"{name:<22} {int(m['N']):>4} {m['p']:>6.4f} {m['H0']/m['lnN']:>7.4f} "
            f"{m['H_star']/m['lnN']:>7.4f} {m['gain_over_lnN']:>9.5f} "
            f"{m['gap_over_lnN']:>9.5f} {m['gain_over_gap']:>9.5f} {m['jiang_boost']:>11.6f}"
        )
        return m

    # 1. Powersets P([n]): exact formula V = (n/16) (ln 3)^2
    for n in range(1, 7):
        fam = list(range(1 << n))
        m = show(f"P([{n}])", fam, n)
        exact_v = (n / 16.0) * (math.log(3.0) ** 2)
        assert abs(m["V"] - exact_v) < 1e-11, (n, m["V"], exact_v)

    # 2. Chains C_N: exact gap < ln 2, converging to ln 2 - 1/2
    for n_sets in [2, 4, 8, 16, 32, 64, 128]:
        fam = [(1 << k) - 1 for k in range(n_sets)]
        m = show(f"Chain C_{n_sets}", fam, n_sets)
        assert m["gap"] < math.log(2.0)

    # 3. Hybrids P([n]) + Chain(K) at p = 0.6 (K = 2^{n-2})
    for n in [3, 4, 5]:
        k_len = 1 << (n - 2)
        full = (1 << n) - 1
        fam = list(range(1 << n)) + [full | (((1 << j) - 1) << n) for j in range(1, k_len + 1)]
        show(f"P([{n}])+C_{k_len} (p=0.6)", fam, n + k_len)

    # 4. F1 and F2 witnesses
    f1 = [7, 11, 15, 21, 23, 26, 27, 28, 29, 30, 31]
    show("F1 witness (n=5)", f1, 5)
    f2 = [6, 9, 12, 13, 14, 15, 17, 18, 19, 22, 23, 25, 27, 29, 30, 31]
    show("F2 witness (n=5)", f2, 5)

    # 5. Exhaustive n = 4 census
    fams4 = enumerate_union_closed(4)
    min_gain_ln = (1e9, None, None)
    min_gain_ln_p5 = (1e9, None, None)
    min_gain_ln_p6 = (1e9, None, None)
    min_gain_gap = (1e9, None, None)
    strict_ok = 0
    for fam in fams4:
        m = analyze_family(fam, 4)
        if m["H0"] < m["H_star"] < m["lnN"]:
            strict_ok += 1
        if m["gain_over_lnN"] < min_gain_ln[0]:
            min_gain_ln = (m["gain_over_lnN"], m, fam)
        if m["p"] <= 0.500001 and m["gain_over_lnN"] < min_gain_ln_p5[0]:
            min_gain_ln_p5 = (m["gain_over_lnN"], m, fam)
        if m["p"] <= 0.600001 and m["gain_over_lnN"] < min_gain_ln_p6[0]:
            min_gain_ln_p6 = (m["gain_over_lnN"], m, fam)
        if m["gain_over_gap"] < min_gain_gap[0]:
            min_gain_gap = (m["gain_over_gap"], m, fam)

    print(f"\n=== Exhaustive n = 4 census ({len(fams4)} families with N >= 2) ===")
    print(f"H(nu_0) < H(nu_*) < ln N verified on {strict_ok}/{len(fams4)} families")
    for label, (_, m, fam) in [
        ("Min gain/lnN overall", min_gain_ln),
        ("Min gain/lnN (p <= 0.5)", min_gain_ln_p5),
        ("Min gain/lnN (p <= 0.6)", min_gain_ln_p6),
        ("Min gain/gap overall", min_gain_gap),
    ]:
        print(
            f"  {label:<24}: N={int(m['N']):2d}, p={m['p']:.4f}, "
            f"gain/lnN={m['gain_over_lnN']:.5f}, gap/lnN={m['gap_over_lnN']:.5f}, "
            f"gain/gap={m['gain_over_gap']:.5f}, fam={fam}"
        )

    # 6. Seeded random sample on n = 5, 6, 7 for low p (p <= 0.6)
    rng = random.Random(20261130)
    low_p_best: dict[str, tuple[float, dict[str, float], int]] = {}
    for n in [5, 6, 7]:
        best_gap = (1e9, None)
        best_gain = (1e9, None)
        checked = 0
        for _ in range(3000):
            k = rng.randint(2, n + 2)
            gens = [0] + [
                sum((1 << b) for b in range(n) if rng.random() < 0.35)
                for _ in range(k)
            ]
            fam = union_closure(gens)
            if len(fam) < 3 or len(fam) > 64:
                continue
            p = max_frequency(fam, n)
            if p > 0.600001:
                continue
            checked += 1
            m = analyze_family(fam, n)
            if m["gap_over_lnN"] < best_gap[0]:
                best_gap = (m["gap_over_lnN"], m)
            if m["gain_over_lnN"] < best_gain[0]:
                best_gain = (m["gain_over_lnN"], m)
        low_p_best[f"n={n}"] = (checked, best_gap[1], best_gain[1])

    print("\n=== Seeded random search (p <= 0.6, N <= 64) ===")
    for key, (checked, mgap, mgain) in low_p_best.items():
        print(
            f"  {key} ({checked} eligible): "
            f"min gap/lnN={mgap['gap_over_lnN']:.5f} (N={int(mgap['N'])}, p={mgap['p']:.4f}), "
            f"min gain/lnN={mgain['gain_over_lnN']:.5f} (N={int(mgain['N'])}, p={mgain['p']:.4f})"
        )


if __name__ == "__main__":
    main()
