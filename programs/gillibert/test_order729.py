from itertools import accumulate, product
import unittest

from order729_census import cosets, endpoint_profiles, verify


class Order729Test(unittest.TestCase):
    def test_prefix_endpoints_in_elementary_plane(self):
        points = list(product(range(3), repeat=2))
        table = tuple(tuple(3 * ((x + a) % 3) + (y + b) % 3
                            for a, b in points) for x, y in points)
        profiles = endpoint_profiles(table)
        lines = {frozenset((0, d, table[d][d])) for d in range(1, 9)}
        self.assertEqual({frozenset(ds) for ds in profiles},
                         {frozenset(range(9)) - line for line in lines})

    def test_verifier_rejects_repeated_coset(self):
        table = [[(x + y) % 9 for y in range(9)] for x in range(9)]
        bits, full = cosets(table, (0, 3, 6))
        verify(table, bits, full, (3, 6), (1, 8), "00")
        with self.assertRaisesRegex(ValueError, "repeated coset"):
            verify(table, bits, full, (3, 6), (1, 8), "01")

    def test_unitriangular_sweep(self):
        for p in (3, 5, 7):
            bases = (product(range(3), repeat=4) if p == 3 else
                     [(1, 0, 0, 1), (1, 1, 0, 1), (1, 1, 1, p - 1), (0, 1, 1, 1)])
            signs = ([1] * (p - 1) + [-1]) * p
            phases = [y % p for y in accumulate(signs)]
            for a, b, c, d in bases:
                if (a*d - b*c) % p == 0:
                    continue

                def q(x, y):
                    return -(a*x + c*y) * (b*x + d*y)

                base = sum(s * q(int(i == 0), y)
                           for i, (s, y) in enumerate(zip(signs, phases))) % p
                slot, extra = next((i, x) for i in range(1, len(signs))
                                   if signs[i] == 1 for x in range(1, p)
                                   if (q(x, phases[i]) - q(0, phases[i]) - x*base) % p)
                state, seen = (0, 0, 0, 0), set()
                for round_ in range(p*p):
                    for i, (s, y) in enumerate(zip(signs, phases)):
                        self.assertNotIn(state, seen)
                        seen.add(state)
                        x = extra if i == slot and round_ % p == p - 1 else int(i == 0)
                        state = tuple((z + s*v) % p for z, v in zip(state, (1, x, y, q(x, y))))
                self.assertEqual(len(seen), p**4)
                self.assertEqual(state, (0, 0, 0, 0))


if __name__ == "__main__":
    unittest.main()
