import unittest


def mul_free_3(p, g1, g2):
    """Multiplication in the free class-two exponent-p group on 3 generators.

    Normal form: a^x b^y c^z [a,b]^u [a,c]^v [b,c]^w, with central commutators.
    """
    x1, y1, z1, u1, v1, w1 = g1
    x2, y2, z2, u2, v2, w2 = g2
    return (
        (x1 + x2) % p,
        (y1 + y2) % p,
        (z1 + z2) % p,
        (u1 + u2 - y1 * x2) % p,
        (v1 + v2 - z1 * x2) % p,
        (w1 + w2 - z1 * y2) % p,
    )


def inv_free_3(p, g):
    x, y, z, u, v, w = g
    return (
        (-x) % p,
        (-y) % p,
        (-z) % p,
        (-u - y * x) % p,
        (-v - z * x) % p,
        (-w - z * y) % p,
    )


def build_heisenberg_steps(p, eps_last):
    """Prefix-saturating Hamiltonian path of H = <a, b> ≅ H_p with last block sign eps_last."""
    steps = []
    join_signs = ([1] * (p - 1) + [-1]) * p
    join_signs = join_signs[:-1]
    for eta in join_signs:
        for _ in range(p - 1):
            steps.append(("a", -eta))
        steps.append(("b", eta))
    for _ in range(p - 1):
        steps.append(("a", -eps_last))
    return steps


def reverse_steps(steps):
    return [(col, -sgn) for col, sgn in reversed(steps)]


def coarse_cycle_signs(p, q, t2):
    """Closed directed Hamiltonian cycle of K_2 = (Z x F_p) / <(q, -t2)>."""
    if t2 % p != 0:
        return [1] * (q * p)
    return ([1] * (p - 1) + [-1]) * q


def choose_drift_signs(p, q, t1, t2):
    """Choose coarse signs eta and drift signs sigma in {+1, -1}^{q*p} with
    sum(sigma) == 0 (mod p) and nonzero cycle drift Gamma (mod p).
    """
    etas = coarse_cycle_signs(p, q, t2)
    L = len(etas)
    assert L == q * p
    phases = []
    I = 0
    for eta in etas:
        phases.append(I % p)
        I += eta
    assert I % q == 0
    c_q = I // q
    sigma = [1] * L
    gamma = (c_q * t1 + sum(phases[k] * sigma[k] for k in range(L))) % p
    if gamma == 0:
        z_idxs = [k for k in range(L) if phases[k] == 0][: p - 1]
        o_idxs = [k for k in range(L) if phases[k] == 1][:1]
        assert len(z_idxs) == p - 1 and len(o_idxs) == 1
        for k in z_idxs + o_idxs:
            sigma[k] = -1
        gamma = (c_q * t1 + sum(phases[k] * sigma[k] for k in range(L))) % p
    assert sum(sigma) % p == 0
    assert gamma != 0
    return etas, sigma, gamma


class PrimeSixthClassTwoTest(unittest.TestCase):
    def test_free_class_two_order_p6(self):
        for p in (3, 5):
            with self.subTest(p=p):
                gens = {
                    ("a", 1): (1, 0, 0, 0, 0, 0),
                    ("a", -1): inv_free_3(p, (1, 0, 0, 0, 0, 0)),
                    ("b", 1): (0, 1, 0, 0, 0, 0),
                    ("b", -1): inv_free_3(p, (0, 1, 0, 0, 0, 0)),
                    ("c", 1): (0, 0, 1, 0, 0, 0),
                    ("c", -1): inv_free_3(p, (0, 0, 1, 0, 0, 0)),
                }
                p1 = build_heisenberg_steps(p, eps_last=1)
                p2 = build_heisenberg_steps(p, eps_last=-1)
                p1_rev = reverse_steps(p1)
                p2_rev = reverse_steps(p2)
                choice = {
                    (1, 1): p1,
                    (-1, 1): p2,
                    (-1, -1): p1_rev,
                    (1, -1): p2_rev,
                }
                etas, sigmas, _ = choose_drift_signs(p, p, 0, 0)
                full_steps = []
                seq = list(zip(sigmas, etas)) * p
                for idx, (sig, eta) in enumerate(seq):
                    full_steps.extend(choice[(sig, eta)])
                    if idx < p**3 - 1:
                        full_steps.append(("c", eta))
                cur = (0, 0, 0, 0, 0, 0)
                verts = {cur}
                for step in full_steps:
                    cur = mul_free_3(p, cur, gens[step])
                    verts.add(cur)
                self.assertEqual(len(verts), p**6)
                counts = {
                    col: sum(1 for c, _ in full_steps if c == col)
                    for col in ("a", "b", "c")
                }
                self.assertEqual(
                    counts,
                    {"a": p**5 * (p - 1), "b": p**3 * (p**2 - 1), "c": p**3 - 1},
                )
                # Final c-exponent is nonzero mod p (Property E propagation).
                self.assertNotEqual(cur[2] % p, 0)

    def test_rank_two_drift_lift_general_q(self):
        for p in (3, 5, 7):
            for q in (p, p**2):
                for t1 in (0, 1):
                    for t2 in (0, 1):
                        with self.subTest(p=p, q=q, t1=t1, t2=t2):
                            etas, sigmas, _ = choose_drift_signs(p, q, t1, t2)
                            i = v1 = v2 = w1 = w2 = 0
                            cosets = set()
                            seq = list(zip(sigmas, etas)) * p
                            for idx, (sig, eta) in enumerate(seq):
                                z1 = (w1 - i * v1) % p
                                z2 = (w2 - i * v2) % p
                                cosets.add((i, z1, z2))
                                if idx == len(seq) - 1:
                                    self.assertNotEqual(i % p, 0)
                                    break
                                carry, ni = divmod(i + eta, q)
                                v1 = (v1 + sig) % p
                                v2 = (v2 + eta) % p
                                w1 = (w1 + i * sig + carry * t1) % p
                                w2 = (w2 + i * eta + carry * t2) % p
                                i = ni
                            self.assertEqual(len(cosets), q * p * p)

    def test_naive_p2_nonclosure(self):
        for p in (3, 5, 7, 11):
            with self.subTest(p=p):
                q = p**2
                # p rounds of (p^2 - 1) positive and 1 negative transition
                phase = (p * (q - 1) - p) % q
                self.assertNotEqual(phase, 0)
                self.assertEqual(phase, (-2 * p) % q)

    def test_order_p7_rank_three_elementary(self):
        """Rank-three elementary abelian defect (q=p, H ≅ W ≅ C_p^3) at order p^7."""
        for p in (3, 5):
            twists = (
                [(t1, t2, t3) for t1 in range(p) for t2 in range(p) for t3 in range(p)]
                if p == 3
                else [(0, 0, 0), (1, 0, 0), (0, 1, 1), (2, 3, 1)]
            )
            for t1, t2, t3 in twists:
                with self.subTest(p=p, twist=(t1, t2, t3)):
                    etas = coarse_cycle_signs(p, p, t3)
                    # Repeat the coarse cycle p^2 times, steering (z1, z2) to (j1, j2).
                    i = v1 = v2 = v3 = w1 = w2 = w3 = 0
                    cosets = set()
                    total = p**4
                    for step in range(total):
                        j1 = (step // (p**3)) % p
                        j2 = (step // (p**2)) % p
                        z1 = (w1 - i * v1) % p
                        z2 = (w2 - i * v2) % p
                        z3 = (w3 - i * v3) % p
                        self.assertEqual((z1, z2), (j1, j2))
                        cosets.add((i, z1, z2, z3))
                        if step == total - 1:
                            break
                        eta = etas[step % (p**2)]
                        carry, ni = divmod(i + eta, p)
                        nxt = step + 1
                        targ1 = (nxt // (p**3)) % p
                        targ2 = (nxt // (p**2)) % p
                        d1 = (eta * (z1 + carry * t1 - targ1) - v1) % p
                        d2 = (eta * (z2 + carry * t2 - targ2) - v2) % p
                        d3 = eta
                        v1 = (v1 + d1) % p
                        v2 = (v2 + d2) % p
                        v3 = (v3 + d3) % p
                        w1 = (w1 + i * d1 + carry * t1) % p
                        w2 = (w2 + i * d2 + carry * t2) % p
                        w3 = (w3 + i * d3 + carry * t3) % p
                        i = ni
                    self.assertEqual(len(cosets), p**4)


if __name__ == "__main__":
    unittest.main()
