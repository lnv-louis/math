from itertools import product
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

from check_census import connected
from search_dihedral_exact import exact_path_family, load_oracle
from search_small_cayley import cayley_edges, check_family, representatives, small_groups


@unittest.skipUnless(shutil.which("gap"), "GAP with SmallGrp is required for the census")
class SmallCayleyTest(unittest.TestCase):
    def test_first_failures(self):
        self.assertEqual([(n, i) for n, i, *_ in small_groups(8, 0)], [(6, 1), (8, 3)])

    def test_symmetric_group_generating_sets(self):
        n, _, _, table, automorphisms = next(small_groups(6, 6))
        connected_reps = [(s, m) for s, m in representatives(table, automorphisms)
                          if connected(n, cayley_edges(table, s))]
        self.assertEqual(len(connected_reps), 5)
        self.assertEqual(sum(m for _, m in connected_reps), 11)

    @unittest.skipUnless(shutil.which("cc"), "C compiler is required for the path oracle")
    def test_symmetric_group_certificates(self):
        n, _, _, table, automorphisms = next(small_groups(6, 6))
        source = Path(__file__).with_name("search_dihedral_exact.c")
        with TemporaryDirectory() as temp:
            library = Path(temp) / "oracle.so"
            subprocess.run(["cc", "-std=c11", "-O2", "-shared", "-fPIC", str(source),
                            "-o", str(library)], check=True)
            oracle = load_oracle(library)
            for s, _ in representatives(table, automorphisms):
                colors = cayley_edges(table, s)
                if connected(n, colors):
                    paths, dual = exact_path_family(n, colors, oracle)
                    self.assertIsNone(dual)
                    self.assertEqual(check_family(table, colors, paths)[0], len(s))


class AlternatingGroupTest(unittest.TestCase):
    def test_a4_words(self):
        one = (0, 1, 2, 3)
        a, b, c = (1, 2, 0, 3), (1, 0, 3, 2), (1, 3, 2, 0)
        letters = dict(a=a, b=b, c=c, A=tuple(a.index(x) for x in one),
                       C=tuple(c.index(x) for x in one))
        for word, color, count in [("aabaabAAbaa", "b", 3), ("aababaabaab", "b", 4),
                                   ("aacaacaaCaa", "c", 3)]:
            path = [one]
            for step in word:
                path.append(tuple(path[-1][i] for i in letters[step]))
            self.assertEqual(len(path), 12)
            self.assertEqual(len(set(path)), 12)
            self.assertEqual(word.lower().count(color), count)


class DicyclicGroupTest(unittest.TestCase):
    def test_quaternion_block_certificate(self):
        def mul(x, y):
            i, j = divmod(x, 2)
            k, l = divmod(y, 2)
            return 2 * ((i + (-1)**j * k + 4 * j * l) % 8) + (j ^ l)

        table = [[mul(x, y) for y in range(16)] for x in range(16)]
        letters = dict(r=2, R=14, y=1)
        colors = cayley_edges(table, [letters["r"], letters["R"], 1, 9])
        family = []
        for weight, word, profile in [(9, "rrrrrrryrrrrrrr", (14, 1)),
                                      (13, "yyyRyyyryyyRyyy", (3, 12))]:
            path = [0]
            for step in word:
                path.append(table[path[-1]][letters[step]])
            self.assertEqual((len(word) - word.count("y"), word.count("y")), profile)
            family.append((weight, path))
        self.assertEqual(check_family(table, colors, family), (2, 2))


class HeisenbergGroupTest(unittest.TestCase):
    def test_spliced_lift_word(self):
        for p in (3, 5, 7, 11, 13):
            with self.subTest(p=p):
                block = "u" * (p - 2) + "v" + ("u" * (p - 1) + "v") * (p - 1)
                word = (block + "v") * (p - 1) + block
                path = [(1, 0, 0)]
                for step in word:
                    x, y, z = path[-1]
                    if step == "u":
                        path.append(((x + 1) % p, y, z))
                    else:
                        path.append((x, (y + 1) % p, (z + x) % p))
                self.assertEqual(len(path), p ** 3)
                self.assertEqual(len(set(path)), p ** 3)
                self.assertEqual((word.count("u"), word.count("v")),
                                 (p ** 3 - p ** 2 - p, p ** 2 + p - 1))

    def test_fair_traversal_despite_zero_cycle_voltages(self):
        elements = list(product(range(3), repeat=3))
        index = {v: i for i, v in enumerate(elements)}
        table = [
            [index[((x + a) % 3, (y + b) % 3, (z + c + x * b) % 3)]
             for a, b, c in elements]
            for x, y, z in elements
        ]
        letters = {c: index[v] for c, v in zip("xXyY", [(1, 0, 0), (2, 0, 0),
                                                        (0, 1, 0), (0, 2, 0)])}
        colors = cayley_edges(table, letters.values())
        word = "xxyxxyxxYxxyxxYXXYxxYxxyxx"
        self.assertEqual(word.lower().count("x"), 18)
        family = []
        for w in (word, word.translate(str.maketrans("xXyY", "yYxX"))):
            path = [0]
            for step in w:
                path.append(table[path[-1]][letters[step]])
            family.append((1, path))
        self.assertEqual(check_family(table, colors, family), (2, 2))


if __name__ == "__main__":
    unittest.main()
