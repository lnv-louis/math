from fractions import Fraction
from itertools import product
from math import lcm
import unittest

from search_small_cayley import cayley_edges, check_family
from test_prime_fourth import closure, model as model_hp_cp, trace


def model_central_product(p):
    """H_p * C_{p^2} in coordinates (x, y, z, d) in F_p^4 with e^p = z."""
    elements = list(product(range(p), repeat=4))
    index = {v: i for i, v in enumerate(elements)}
    table = [
        [
            index[
                (
                    (x + a) % p,
                    (y + b) % p,
                    (z + c + x * b + (d + e) // p) % p,
                    (d + e) % p,
                )
            ]
            for a, b, c, e in elements
        ]
        for x, y, z, d in elements
    ]
    return elements, index, table


def model_rank_two_class_two(p):
    """(C_{p^2} x C_p) : C_p in coordinates (x mod p^2, y mod p, w mod p)."""
    elements = [(x, y, w) for x in range(p * p) for y in range(p) for w in range(p)]
    index = {v: i for i, v in enumerate(elements)}
    table = [
        [
            index[((x + a) % (p * p), (y + b) % p, (w + c + x * b) % p)]
            for a, b, c in elements
        ]
        for x, y, w in elements
    ]
    return elements, index, table


def rev_word(table, word):
    return [table[g].index(0) for g in reversed(word)]


def heisenberg_word(p):
    if p == 3:
        return "uuvuuvuuVuuvuuVUUVuuVuuvuu"
    row = "u" * (p - 2) + "v" + ("u" * (p - 1) + "v") * (p - 1)
    return (row + "v") * (p - 1) + row


def lift_hp_cp_three_color(p, index, table, s3):
    """G18 fair traversal for any 3-color generating set of H_p x C_p."""
    elems = [None] * (p**4)
    for coord, idx in index.items():
        elems[idx] = coord
    inv3 = [table[g].index(0) for g in s3]
    word_hp = heisenberg_word(p)
    heavy = p * word_hp.lower().count("u")
    light = p * word_hp.lower().count("v")

    central = [i for i in range(3) if elems[s3[i]][0] == 0 and elems[s3[i]][1] == 0]
    if central:
        c_idx = central[0]
        a_idx, b_idx = [i for i in range(3) if i != c_idx]
        w1 = 2 * p**4 - 3 * p**3 + 1
        w2 = p**4 - 3 * p + 2
        fam = []
        for i, j in [(a_idx, b_idx), (b_idx, a_idx)]:
            steps = dict(zip("uvUV", (s3[i], s3[j], inv3[i], inv3[j])))
            block = [steps[ch] for ch in word_hp]
            fam.append((w1, trace(table, (block + [s3[c_idx]]) * (p - 1) + block)))
            c_blk = [s3[c_idx]] * (p - 1)
            w_cart = []
            for step in block:
                w_cart.extend(c_blk)
                w_cart.append(step)
            w_cart.extend(c_blk)
            fam.append((w2, trace(table, w_cart)))
        return fam

    nc = [
        (i, j)
        for i in range(3)
        for j in range(3)
        if i != j and table[s3[i]][s3[j]] != table[s3[j]][s3[i]]
    ]
    if len(nc) == 6:
        choices = [(0, 1, 1), (1, 2, 1), (2, 0, 1)]
    else:
        deg = [sum(1 for i, _ in nc if i == x) for x in range(3)]
        mid = deg.index(2)
        others = [x for x in range(3) if x != mid]
        w_a = (p**4 - 1) - 3 * light
        w_b = 3 * heavy - (p**4 - 1)
        choices = [
            (mid, others[0], w_a),
            (mid, others[1], w_a),
            (others[0], mid, w_b),
            (others[1], mid, w_b),
        ]
    fam = []
    for i, j, w in choices:
        k = 3 - i - j
        steps = dict(zip("uvUV", (s3[i], s3[j], inv3[i], inv3[j])))
        block = [steps[ch] for ch in word_hp]
        fam.append((w, trace(table, (block + [s3[k]]) * (p - 1) + block)))
    return fam


def mix_families(weighted_families):
    """Combine (target_weight, [(w, path), ...]) into one integer-weighted family."""
    totals = [sum(w for w, _ in fam) for _, fam in weighted_families]
    common = lcm(*totals)
    out = []
    for (target_w, fam), tot in zip(weighted_families, totals):
        scale = target_w * (common // tot)
        for w, path in fam:
            out.append((w * scale, path))
    return out


class PrimeFourthClassTwoTest(unittest.TestCase):
    def test_order81_obstruction_fair_traversal(self):
        index, table = model_hp_cp(3)
        u, v = index[1, 0, 0, 0], index[0, 1, 0, 0]
        uv = table[u][v]
        a = index[1, 0, 0, 1]
        gens = [u, v, uv, a]
        invs = [table[g].index(0) for g in gens]
        colors = cayley_edges(table, gens + invs)

        word3 = heisenberg_word(3)
        # Q_a: lift G17 fair traversal of H_3 = <u, v, uv> across cosets by a
        fam_a = []
        for i, j in [(0, 1), (1, 2), (2, 0)]:
            steps = dict(zip("uvUV", (gens[i], gens[j], invs[i], invs[j])))
            block = [steps[ch] for ch in word3]
            fam_a.append((1, trace(table, (block + [a]) * 2 + block)))

        # Q_u, Q_v, Q_{uv}: G18 fair traversals of the three 3-color deletions
        weighted = []
        for idx in range(3):
            sub = [gens[j] for j in range(4) if j != idx]
            weighted.append((9, lift_hp_cp_three_color(3, index, table, sub)))
        weighted.append((10, fam_a))

        family = mix_families(weighted)
        self.assertEqual(len(family), 14)
        check_family(table, colors, family)

    def test_hp_cp_index_p2_essential_deletion(self):
        for p in (3, 5):
            with self.subTest(p=p):
                index, table = model_hp_cp(p)
                elems = [None] * (p**4)
                for coord, idx in index.items():
                    elems[idx] = coord
                u = index[1, 0, 0, 0]
                v = index[0, 1, 0, 0]
                e = index[0, 0, 0, 1]
                ve = table[v][e]
                gens = [v, e, ve, u]
                invs = [table[g].index(0) for g in gens]
                colors = cayley_edges(table, gens + invs)
                self.assertEqual(
                    [len(closure(table, gens[:i] + gens[i + 1 :])) for i in range(4)],
                    [p**4, p**4, p**4, p**2],
                )

                # Parabolic coset lifting of nonzero-y paths on H_u = <v, e, ve>
                u_inv = table[u].index(0)
                fam_u = []
                for i, j in [(0, 1), (1, 2), (2, 0)]:
                    s1, s2 = gens[i], gens[j]
                    s1_inv = invs[i]
                    if elems[s2][1] != 0:
                        w = ([s1] * (p - 1) + [s2]) * (p - 1) + [s1] * (p - 1)
                    else:
                        w = (
                            [s1_inv] * (p - 1)
                            + [s2]
                            + ([s1] * (p - 1) + [s2]) * (p - 2)
                            + [s1] * (p - 1)
                        )
                    self.assertNotEqual(elems[trace(table, w)[-1]][1], 0)
                    w_rev = rev_word(table, w)
                    full = []
                    for r in range(p):
                        for _ in range(p - 1):
                            full.extend(w)
                            full.append(u)
                        if r < p - 1:
                            full.extend(w_rev)
                            full.append(u_inv)
                    full.extend(w)
                    fam_u.append((1, trace(table, full)))

                weighted = []
                for idx in range(3):
                    sub = [gens[j] for j in range(4) if j != idx]
                    weighted.append((p**2 - 3, lift_hp_cp_three_color(p, index, table, sub)))
                weighted.append((p**2 + 1, fam_u))
                check_family(table, colors, mix_families(weighted))

    def test_central_product_three_color_mixed_and_central(self):
        for p in (3, 5):
            with self.subTest(p=p):
                elems, index, table = model_central_product(p)
                u = index[1, 0, 0, 0]
                v = index[0, 1, 0, 0]
                e = index[0, 0, 0, 1]
                ue = index[1, 0, 0, 1]  # order p^2, noncentral

                # 1. Central generator e with noncommuting (u, v) generating H_p
                s_cent = [u, v, e]
                inv_cent = [table[g].index(0) for g in s_cent]
                colors_cent = cayley_edges(table, s_cent + inv_cent)
                word_hp = heisenberg_word(p)
                w1 = 2 * p**4 - 3 * p**2 + 1
                w2 = p**4 - 3 * p + 2
                fam_cent = []
                # H_p blocks joined by e
                for i, j in [(0, 1), (1, 0)]:
                    steps = dict(zip("uvUV", (s_cent[i], s_cent[j], inv_cent[i], inv_cent[j])))
                    block = [steps[ch] for ch in word_hp]
                    fam_cent.append((w1, trace(table, (block + [e]) * (p - 1) + block)))
                # <e> blocks (order p^2) joined by fair traversal of G/<e> = C_p^2
                e_blk = [e] * (p * p - 1)
                for s1, s2 in [(u, v), (v, u)]:
                    q_word = ([s1] * (p - 1) + [s2]) * (p - 1) + [s1] * (p - 1)
                    full = []
                    for step in q_word:
                        full.extend(e_blk)
                        full.append(step)
                    full.extend(e_blk)
                    fam_cent.append((w2, trace(table, full)))
                check_family(table, colors_cent, fam_cent)

                # 2. Non-central 3-color set {u, v, ue}: noncommutation is a 2-edge path
                #    (u, v) -> H_p, (ue, v) -> M_{p^3}, (u, ue) commute
                s_mix = [v, u, ue]
                inv_mix = [table[g].index(0) for g in s_mix]
                colors_mix = cayley_edges(table, s_mix + inv_mix)
                # Three sector paths:
                # P1 (v-heavy via (v, u) on H_p):
                steps_vu = dict(zip("uvUV", (v, u, inv_mix[0], inv_mix[1])))
                blk_vu = [steps_vu[ch] for ch in word_hp]
                p1 = trace(table, (blk_vu + [ue]) * (p - 1) + blk_vu)
                # P2 (u-heavy via (u, v) on H_p):
                steps_uv = dict(zip("uvUV", (u, v, inv_mix[1], inv_mix[0])))
                blk_uv = [steps_uv[ch] for ch in word_hp]
                p2 = trace(table, (blk_uv + [ue]) * (p - 1) + blk_uv)
                # P3 (ue-heavy via (ue, v) on M_{p^3}, order-p^2 blocks):
                blk_ue = ([ue] * (p * p - 1) + [v]) * (p - 1) + [ue] * (p * p - 1)
                p3 = trace(table, (blk_ue + [u]) * (p - 1) + blk_ue)

                # Compute exact three_sector_mix weights from profiles
                t = Fraction(p**4 - 1, 3)
                profs = []
                for path in (p1, p2, p3):
                    counts = [0, 0, 0]
                    for x, y in zip(path, path[1:]):
                        step = table[table[x].index(0)][y]
                        for c_i in range(3):
                            if step == s_mix[c_i] or step == inv_mix[c_i]:
                                counts[c_i] += 1
                    profs.append(counts)
                a1, b1 = t - profs[0][1], t - profs[0][2]
                c2, d2 = t - profs[1][0], t - profs[1][2]
                e3, f3 = t - profs[2][0], t - profs[2][1]
                w_fracs = [
                    c2 * e3 + c2 * f3 + d2 * e3,
                    a1 * e3 + a1 * f3 + b1 * f3,
                    a1 * d2 + b1 * c2 + b1 * d2,
                ]
                denom = lcm(*(wf.denominator for wf in w_fracs))
                w_ints = [int(wf * denom) for wf in w_fracs]
                check_family(table, colors_mix, list(zip(w_ints, (p1, p2, p3))))

    def test_rank_two_class_two_two_color_and_subcases(self):
        for p in (3, 5):
            with self.subTest(p=p):
                _, index, table = model_rank_two_class_two(p)
                u = index[1, 0, 0]
                u_inv = table[u].index(0)
                v = index[0, 1, 0]
                v_inv = table[v].index(0)

                # 1. {u, v} with orders (p^2, p)
                colors = cayley_edges(table, [u, u_inv, v, v_inv])
                # u-heavy: cosets of <u> (order p^2, index p^2)
                wu_plus = [u_inv] * (p * p - 1)
                wu_minus = [u] * (p * p - 1)
                w_uheavy = []
                for r in range(p):
                    for _ in range(p - 1):
                        w_uheavy.extend(wu_plus)
                        w_uheavy.append(v)
                    if r < p - 1:
                        w_uheavy.extend(wu_minus)
                        w_uheavy.append(v_inv)
                w_uheavy.extend(wu_plus)
                p_uheavy = trace(table, w_uheavy)

                # v-heavy: cosets of <v> (order p, index p^3)
                wv_plus = [v_inv] * (p - 1)
                wv_minus = [v] * (p - 1)
                w_vheavy = []
                for r in range(p):
                    for _ in range(p * p - 1):
                        w_vheavy.extend(wv_plus)
                        w_vheavy.append(u)
                    if r < p - 1:
                        w_vheavy.extend(wv_minus)
                        w_vheavy.append(u_inv)
                w_vheavy.extend(wv_plus)
                p_vheavy = trace(table, w_vheavy)

                w1 = p**4 - 2 * p**3 + 1
                w2 = p**4 - 2 * p**2 + 1
                check_family(table, colors, [(w1, p_uheavy), (w2, p_vheavy)])

                # 2. Both generators order p^2: {u, u^r v} for every r in 1..p-1
                for r_shift in range(1, p):
                    vr = index[r_shift, 1, 0]
                    vr_inv = table[vr].index(0)
                    w_ur = []
                    for rnd in range(p):
                        for _ in range(p - 1):
                            w_ur.extend(wu_plus)
                            w_ur.append(vr)
                        if rnd < p - 1:
                            w_ur.extend(wu_minus)
                            w_ur.append(vr_inv)
                    w_ur.extend(wu_plus)
                    path_ur = trace(table, w_ur)
                    self.assertEqual(len(set(path_ur)), p**4)

                # 3. Subcase 3b: H_c = <v, a^p z^t> = C_p^2, with a path having nonzero delta_d too
                for t_val in (0, 1):
                    e2 = index[p, 0, t_val]
                    # Use (v_inv^{p-1} e2)^{p-1} v_inv^{p-1}? Wait: its dy = 0!
                    # Flip first v_inv block to v: disp = 2*v - e2 -> dy = 2 != 0 AND dd = -1 != 0!
                    w_hc = (
                        [v] * (p - 1)
                        + [e2]
                        + ([v_inv] * (p - 1) + [e2]) * (p - 2)
                        + [v_inv] * (p - 1)
                    )
                    w_hc_rev = rev_word(table, w_hc)
                    if t_val == 0:
                        full = []
                        for rnd in range(p):
                            for _ in range(p - 1):
                                full.extend(w_hc)
                                full.append(u)
                            if rnd < p - 1:
                                full.extend(w_hc_rev)
                                full.append(u_inv)
                        full.extend(w_hc)
                    else:
                        full = (w_hc + [u]) * (p * p - 1) + w_hc
                    self.assertEqual(len(set(trace(table, full))), p**4)
