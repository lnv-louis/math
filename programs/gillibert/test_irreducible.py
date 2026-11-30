from itertools import combinations
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

import pynauty

from check_census import neighbors
from search_irreducible_cayley import color_data, load, representatives
from search_vt_trans import graphs

HERE = Path(__file__).resolve().parent


def gap(command, output):
    script = f'Read("{HERE / "cayley_groups.g"}");; Read("{HERE / "census_groups.g"}");; {command};; QUIT;'
    output.write_text(subprocess.run(["gap", "-q", "-b", "-c", script], capture_output=True,
                                     text=True, check=True).stdout)


def brute_force(colors, outside):
    generating = lambda s: all(s & o for o in outside)
    k, count = len(colors), 0
    for size in range(1, k + 1):
        for chosen in combinations(range(k), size):
            s = sum(1 << i for i in chosen)
            if not generating(s):
                continue
            rest = [1 << i for i in chosen[1:]]
            splits = False
            for t in range(1 << len(rest)):
                a = (1 << chosen[0]) | sum(b for j, b in enumerate(rest) if t >> j & 1)
                if a != s and generating(a) and generating(s ^ a):
                    splits = True
                    break
            count += not splits
    return count


@unittest.skipUnless(shutil.which("gap") and shutil.which("cc"), "GAP and a C compiler are required")
class IrreducibleTest(unittest.TestCase):
    def test_symmetric_group_s4(self):
        with TemporaryDirectory() as temp:
            groups, binary = Path(temp) / "groups.txt", Path(temp) / "irreducible"
            gap("ExportIrreducibleGroups(24, 24)", groups)
            subprocess.run(["cc", "-O2", str(HERE / "irreducible_sets.c"), "-o", str(binary)],
                           check=True)
            group = next(g for g in load(groups) if g[1] == 12)
            colors, outside, permutations = color_data(*group[3:])
            reps, labeled = representatives(colors, outside, permutations, binary)
            self.assertEqual(labeled, brute_force(colors, outside))
            self.assertEqual(sum(size for _, size in reps), labeled)

    def test_petersen_is_an_orbital_graph(self):
        with TemporaryDirectory() as temp:
            groups = Path(temp) / "trans10.txt"
            gap("ExportMinTrans(10)", groups)
            outer = [(i, (i + 1) % 5) for i in range(5)]
            inner = [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
            edges = {tuple(sorted(e)) for e in outer + inner + [(i, i + 5) for i in range(5)]}
            petersen = pynauty.certificate(
                pynauty.Graph(10, adjacency_dict=dict(enumerate(neighbors(10, edges)))))
            found = [pynauty.certificate(pynauty.Graph(
                10, adjacency_dict=dict(enumerate(neighbors(10, set(map(tuple, e)))))))
                for *_, e in graphs(groups)]
            self.assertIn(petersen, found)


if __name__ == "__main__":
    unittest.main()
