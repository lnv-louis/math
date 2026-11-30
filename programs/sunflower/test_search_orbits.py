import unittest
from itertools import combinations, product
from math import comb

from search_orbits import self_conflict, solve, uniform_orbits
from search_spread import mask, projective_seed, substitute, sunflower


class OrbitSearchTest(unittest.TestCase):
    def test_matches_exhaustive_search(self):
        for width, ground, group, fixed in (
            (3, 7, "cyclic", 1),
            (3, 8, "product-2", 0),
            (3, 7, "agl", 0),
            (3, 8, "psl", 0),
            (3, 8, "agl", 0),
            (3, 9, "psl", 0),
        ):
            orbits = uniform_orbits(width, ground, group, fixed)
            self.assertEqual(len({edge for orbit in orbits for edge in orbit}),
                             comb(ground, width))
            for intersecting in (False, True):
                with self.subTest(group=group, intersecting=intersecting):
                    best = 0
                    for select in product((False, True), repeat=len(orbits)):
                        family = [edge for selected, orbit in zip(select, orbits)
                                  if selected for edge in orbit]
                        if len(family) <= best:
                            continue
                        if intersecting and any(not a & b for a, b in combinations(family, 2)):
                            continue
                        if not any(sunflower(*triple) for triple in combinations(family, 3)):
                            best = len(family)
                    allowed = [o for o in orbits if not self_conflict(o, intersecting)]
                    witness, bound, status = solve(allowed, width, ground, intersecting, 10)
                    self.assertEqual((len(witness), bound, status), (best, best, "OPTIMAL"))

    def test_ahs_width_four(self):
        orbits = uniform_orbits(4, 9, "ahs", 0)
        for intersecting in (False, True):
            allowed = [o for o in orbits if not self_conflict(o, intersecting)]
            witness, bound, status = solve(allowed, 4, 9, intersecting, 10)
            self.assertEqual((len(witness), bound, status), (27, 27, "OPTIMAL"))

    def test_projective_wreath_width_six(self):
        triangle = tuple(map(mask, combinations(range(3), 2)))
        seed = set(substitute(triangle, projective_seed()))
        orbits = uniform_orbits(6, 18, "projective-wreath", 0)
        self.assertIn(tuple(sorted(seed)), orbits)
        allowed = [o for o in orbits if not self_conflict(o, True)]
        witness, bound, status = solve(allowed, 6, 18, True, 10)
        self.assertEqual((len(witness), bound, status), (300, 300, "OPTIMAL"))


if __name__ == "__main__":
    unittest.main()
