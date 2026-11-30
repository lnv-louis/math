import unittest
from importlib.util import find_spec

from check_census import verify

HAS_SCIPY = find_spec("scipy") is not None
if HAS_SCIPY:
    from search_dihedral import family, graph, representatives


@unittest.skipUnless(HAS_SCIPY, "SciPy is required for the search")
class DihedralSearchTest(unittest.TestCase):
    def test_connected_generator_orbits(self):
        reps = list(representatives(4))
        self.assertEqual(len(reps), 16)
        self.assertEqual(sum(multiplicity for _, _, multiplicity in reps), 48)

    def test_mixed_involution_family(self):
        n, rotations, reflections = 4, (2,), (0, 1)
        colors = graph(n, rotations, reflections)
        paths = family(n, colors, 144, (n, rotations, reflections))
        self.assertIsNotNone(paths)
        shift = [(u // n) * n + (u + 1) % n for u in range(2 * n)]
        flip = [(1 - u // n) * n + (-u) % n for u in range(2 * n)]
        orbit_count, _ = verify(2 * n, set(colors),
                                {"generators": [shift, flip], "paths": paths})
        self.assertEqual(orbit_count, 3)


if __name__ == "__main__":
    unittest.main()
