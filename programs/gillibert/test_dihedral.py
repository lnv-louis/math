from fractions import Fraction
from importlib.util import find_spec
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

from check_census import verify
from search_dihedral import family, graph, representatives
from search_dihedral_exact import check_record, exact_family, exact_mixture, load_oracle

HAS_SCIPY = find_spec("scipy") is not None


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


class ExactDihedralSearchTest(unittest.TestCase):
    def test_degree_bound(self):
        expected = [(r, f, k) for r, f, k in representatives(8)
                    if 2 * len(r) - (4 in r) + len(f) <= 5]
        self.assertEqual(list(representatives(8, 5)), expected)

    def test_rational_mixture_and_separator(self):
        profiles = {(2, 0): "a", (1, 1): "b"}
        mix, dual = exact_mixture((Fraction(4, 3), Fraction(2, 3)), profiles)
        self.assertEqual({p: w for w, p in mix}, {"a": 1, "b": 2})
        self.assertIsNone(dual)
        mix, dual = exact_mixture((0, 2), profiles)
        self.assertIsNone(mix)
        self.assertGreater(2 * dual[1], 0)
        self.assertTrue(all(sum(a * b for a, b in zip(dual, p)) <= 0 for p in profiles))

    @unittest.skipUnless(shutil.which("cc"), "C compiler is required for the exact oracle")
    def test_exact_mixed_involution_family(self):
        n, r, f = 4, (2,), (0, 1)
        src = Path(__file__).with_name("search_dihedral_exact.c")
        with TemporaryDirectory() as temp:
            lib = Path(temp) / "oracle.so"
            subprocess.run(["cc", "-std=c11", "-O2", "-shared", "-fPIC", str(src),
                            "-o", str(lib)], check=True)
            paths, dual = exact_family(n, graph(n, r, f), load_oracle(lib))
        self.assertIsNone(dual)
        self.assertEqual(check_record(n, r, f, paths)[0], 3)


if __name__ == "__main__":
    unittest.main()
