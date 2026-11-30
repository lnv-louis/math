from itertools import permutations
import unittest

from check_cyclic_cosets import circulant_orders, circulant_profiles, modular_groups_check


class CyclicCosetsTest(unittest.TestCase):
    def test_circulant_with_nonunit_steps(self):
        self.assertEqual(circulant_orders(6), 13)
        self.assertEqual(circulant_profiles(6), (17, set()))

    def test_nonnormal_cyclic_factors(self):
        self.assertEqual(modular_groups_check(), 10)

    def test_directed_integer_hole(self):
        # Each ordering of the two +1 steps and one +2 step returns to zero.
        for order in set(permutations((1, 1, 2))):
            vertices = [0]
            for s in order:
                vertices.append((vertices[-1] + s) % 4)
            self.assertLess(len(set(vertices)), 4)


if __name__ == "__main__":
    unittest.main()
