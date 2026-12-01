from itertools import combinations
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import pynauty

from check_census import connected, edge, neighbors
from search_irreducible_cayley import color_data, load, representatives
from search_vt_trans import certify, essential_masks, graphs

HERE = Path(__file__).resolve().parent


def gap(command, output):
    script = (f'SetInfoLevel(InfoPerformance,0);; Read("{HERE / "cayley_groups.g"}");; '
              f'Read("{HERE / "census_groups.g"}");; {command};; QUIT;')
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


class OrbitalCoverTest(unittest.TestCase):
    def test_essential_masks_match_all_connected_single_deletions(self):
        n = 12
        classes = [{edge(v, (v + step) % n) for v in range(n)}
                   for step in range(1, n // 2 + 1)]
        unions = [set().union(*(c for i, c in enumerate(classes) if mask >> i & 1))
                  for mask in range(1 << len(classes))]
        expected = {mask for mask, edges in enumerate(unions) if connected(n, edges)
                    and any(not connected(n, unions[mask ^ (1 << i)])
                            for i in range(len(classes)) if mask >> i & 1)}
        self.assertEqual(set(essential_masks(n, classes)), expected)
        self.assertIn(1, expected)
        self.assertNotIn((1 << len(classes)) - 1, expected)

    @patch("search_vt_trans.thinned_family", return_value=[(1, [0, 1, 2, 3, 4, 5])])
    @patch("search_vt_trans.path_family", return_value=None)
    @patch("search_vt_trans.load_oracle")
    def test_certify_can_retry_unresolved_graph_with_thinned_paths(self, load_oracle, _, retry):
        candidate = (6, 1, 1, [edge(v, (v + 1) % 6) for v in range(6)])
        self.assertIsNone(certify((candidate, "oracle.so", True, 0))[3])
        n, i, mask, record = certify((candidate, "oracle.so", True, 1200))
        self.assertEqual((n, i, mask, record["id"]), (6, 1, 1, "T6.1.1"))
        retry.assert_called_once()
        self.assertEqual(retry.call_args.args[2], load_oracle.return_value)
        self.assertEqual(retry.call_args.kwargs["rounds"], 1200)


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
