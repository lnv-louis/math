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
