import unittest
from itertools import combinations

from search_lns import member_index, optimize, verify
from search_spread import mask, sunflower


class NeighbourhoodSearchTest(unittest.TestCase):
    def test_verify_accepts_nonempty_and_empty_families(self):
        family = tuple(map(mask, combinations(range(3), 2)))
        verify(family, 2, 3, True)
        verify((), 2, 3, True)
        verify((0b0011, 0b1100), 2, 4, False)

    def test_verify_rejects_invalid_families(self):
        for family in ((0b0011, 0b0011), (0b0111,), (0b10001,), (-3,)):
            with self.subTest(family=family), self.assertRaisesRegex(ValueError, "invalid uniform"):
                verify(family, 2, 4, False)
        with self.assertRaisesRegex(ValueError, "disjoint pair"):
            verify((0b0011, 0b1100), 2, 4, True)
        with self.assertRaisesRegex(ValueError, "sunflower triple"):
            verify((0b0011, 0b0101, 0b1001), 2, 4, True)
        with self.assertRaisesRegex(ValueError, "sunflower triple"):
            verify((0b000011, 0b001100, 0b110000), 2, 6, False)

    def test_matches_exhaustive_search(self):
        width, ground = 2, 5
        edges = tuple(map(mask, combinations(range(ground), width)))
        compatible = member_index(width, ground)
        for fixed in ((), (0b00011,), (0b00011, 0b00101)):
            for intersecting in (False, True):
                with self.subTest(fixed=fixed, intersecting=intersecting):
                    eligible = [
                        e for e in edges if e not in fixed
                        and (not intersecting or all(e & a for a in fixed))
                        and not any(sunflower(e, a, b) for a, b in combinations(fixed, 2))
                    ]
                    self.assertEqual(compatible(fixed, intersecting), eligible)
                    best = len(fixed)
                    for n in range(1, len(eligible) + 1):
                        for chosen in combinations(eligible, n):
                            trial = fixed + chosen
                            if intersecting and any(not a & b for a, b in combinations(trial, 2)):
                                continue
                            if not any(sunflower(*t) for t in combinations(trial, 3)):
                                best = len(trial)
                    witness, status = optimize(fixed, eligible, frozenset(), intersecting, 1)
                    self.assertEqual((len(witness), status), (best, "OPTIMAL"))
                    verify(witness, width, ground, intersecting)
        self.assertEqual(optimize((), (), frozenset(), True, 1), ((), "OPTIMAL"))


if __name__ == "__main__":
    unittest.main()
