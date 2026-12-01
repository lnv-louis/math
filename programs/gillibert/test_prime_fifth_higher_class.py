from pathlib import Path
import shutil
import subprocess
import unittest

from prime_fifth_census import check_census


HERE = Path(__file__).resolve().parent


class PrimeFifthHigherClassTest(unittest.TestCase):
    @unittest.skipUnless(shutil.which("gap"), "GAP with SmallGrp is required for the census")
    def test_index_27_certificates(self):
        data = subprocess.run(
            ["gap", "-q", "-b", "-c", 'Read("prime_fifth_groups.g");; '
             "ExportPrimeFifthGroups(3);; QUIT;"],
            cwd=HERE, capture_output=True, text=True, check=True,
        ).stdout
        self.assertEqual(check_census(data, HERE / "prime_fifth_certificates.json"), 557)

    def test_two_modified_phases_lift_a_line(self):
        for p in (5, 7, 11):
            half, quarter = pow(2, -1, p), pow(4, -1, p)
            squares = {x*x % p for x in range(p)}
            r, s = p - 2, p - 1
            center = (r + s) * half % p
            for twist in range(p):
                with self.subTest(p=p, twist=twist):
                    sign, t = next((sign, t) for sign in (1, -1) for t in range(p)
                                   if t not in (half, -half % p)
                                   and (t*t + quarter - sign*twist)*half % p not in squares)
                    j = (center + t) % p
                    x = y = z = 0
                    cosets = set()
                    for _ in range(p):
                        for column in range(p):
                            for phase in range(p):
                                quadratic = phase * (phase - 1) // 2
                                coset = (phase, (y - phase*x) % p, (z - quadratic*x) % p)
                                self.assertNotIn(coset, cosets)
                                cosets.add(coset)
                                eps = -sign if phase in (r, j) else sign
                                if column == p - 1 and phase in (r, s):
                                    eps = -eps
                                x = (x + eps) % p
                                y = (y + eps*phase) % p
                                z = (z + eps*quadratic) % p
                            z = (z + twist) % p
                    self.assertEqual(len(cosets), p**3)

    def test_exponent_p_squared_supplies_central_drift(self):
        for p in (5, 7):
            for r in range(p):
                with self.subTest(p=p, join_phase=r):
                    e = 1 if (1 + r) % p else -1
                    x = y = i = 0
                    cosets = set()
                    for _ in range(p**2):
                        for j in range(p):
                            self.assertNotIn((x, y), cosets)
                            cosets.add((x, y))
                            eta = -1 if j == p - 1 else 1
                            power = (i + e if eta == 1 else i - e - r) % p
                            x = (x + eta * (1 + p * (power * (power - 1) // 2))) % p**2
                            y = (y + eta * power) % p
                            i = (i + eta * (e + r)) % p
                    self.assertEqual(len(cosets), p**3)
                    self.assertEqual((x, y, i), (0, 0, 0))

    def test_matched_exponent_outside_line(self):
        for p in (5, 7, 11):
            half = pow(2, -1, p)
            for e in (1, -1):
                with self.subTest(p=p, endpoint=e):
                    r = -e
                    t = y = z = i = 0
                    cosets = set()
                    for row in range(p**2):
                        for j in range(p):
                            self.assertNotIn((t, y, z), cosets)
                            cosets.add((t, y, z))
                            eta = -1 if j == p - 1 else 1
                            eps = e * eta
                            if row % p == 0 and j >= p - 2:
                                eps = -eps
                            power = i + eps - (r if eta == -1 else 0)
                            t = (t + eta) % p
                            y = (y + eta * power) % p
                            z = (z + eta * half * power**2) % p
                            i = (i + eps + r * eta) % p
                    self.assertEqual(len(cosets), p**3)
                    self.assertEqual((t, y, z, i), (0, 0, 0, 0))

    def test_rank_three_central_splice(self):
        # Coordinates are d, b0, c, v, z, with [c,d]=v and [c,b0]=z.
        for p in (5, 7):
            half, twelfth = pow(2, -1, p), pow(12, -1, p)
            for c_bracket, d_bracket in ((1, 0), (0, 1), (1, 1)):
                def bracket(x, y):
                    return (0, 0, 0, x[2]*y[0] - y[2]*x[0],
                            x[2]*y[1] - y[2]*x[1]
                            + (c_bracket*x[2] + d_bracket*x[0])*y[3]
                            - (c_bracket*y[2] + d_bracket*y[0])*x[3])

                def product(x, y):
                    xy = bracket(x, y)
                    xx_y, yy_x = bracket(x, xy), bracket(xy, y)
                    return tuple((a + b + half*ab + twelfth*(aab + bba)) % p
                                 for a, b, ab, aab, bba in zip(x, y, xy, xx_y, yy_x))

                def coset(x):
                    return product(x, (-x[0], -x[1], 0, 0, 0))[2:]

                for free in (True, False):
                    with self.subTest(p=p, c_bracket=c_bracket, d_bracket=d_bracket, free=free):
                        base = [0] * p**2 if free else [-1, 1] + [-1] * (p - 1) + [1] * (p**2 - p - 1)
                        variant = base.copy()
                        variant[:2] = [1, -1]

                        def traverse(signs, x):
                            for j, sign in enumerate(signs):
                                yield x
                                eta = -1 if j % p == p - 1 else 1
                                x = product(product(x, (eta, sign, 0, 0, 0)), (0, 0, eta, 0, 0))
                            yield x

                        zero = (0, 0, 0, 0, 0)

                        base_return, variant_return = (list(traverse(signs, zero))[-1]
                                                       for signs in (base, variant))
                        self.assertEqual(base_return[:4], zero[:4])
                        self.assertEqual(variant_return[:4], zero[:4])
                        self.assertNotEqual(base_return, variant_return)
                        signs, drift = (base, base_return[4]) if base_return[4] else (variant, variant_return[4])
                        cosets = {coset(x) for j in range(p)
                                  for x in list(traverse(signs, (0, 0, 0, 0, j*drift)))[:-1]}
                        self.assertEqual(len(cosets), p**3)

    def test_unrestricted_outside_line(self):
        for p in (5, 7):
            half = pow(2, -1, p)
            for r in range(p):
                with self.subTest(p=p, join_phase=r):
                    t = y = z = i = 0
                    cosets = set()
                    for step in range(1, p**3 + 1):
                        self.assertNotIn((t, y, z), cosets)
                        cosets.add((t, y, z))
                        direction = 2 if step % p**2 == 0 else int(step % p == 0)
                        eps = (direction - i) % p
                        power = (i + eps) % p
                        t = (t + 1) % p
                        y = (y + power) % p
                        z = (z + half*power**2) % p
                        i = (i + eps + r) % p
                    self.assertEqual(len(cosets), p**3)
