import unittest
from itertools import combinations, product
from math import comb


class TraceBoundsTest(unittest.TestCase):
    def test_cross_two_residues(self):
        anchor = frozenset(range(3))
        pairs = [frozenset(pair) for pair in combinations(anchor, 2)]
        # At most six leaves outside the anchor in H; J may use three new points.
        triples = list(map(frozenset, combinations(range(12), 3)))
        leaves = [choice for size in range(3) for choice in combinations(range(3, 9), size)]
        hits = {triple: {other for other in triples if len(triple & other) >= 2}
                for triple in triples}
        for include_anchor in (False, True):
            for choices in product(leaves, repeat=3):
                if any(len(choice) + include_anchor > 2 for choice in choices):
                    continue
                family = [pair | {leaf} for pair, choice in zip(pairs, choices) for leaf in choice]
                if include_anchor:
                    family.append(anchor)
                self.assertLessEqual(len(family), 6)
                if len(family) >= 5:
                    self.assertEqual(set.intersection(*(hits[triple] for triple in family)),
                                     {anchor})

    def test_trace_size_relaxation(self):
        for width, expected in ((5, 76), (6, 132)):
            with self.subTest(width=width):
                triples = list(map(frozenset, combinations(range(width), 3)))
                neighbors = [{j for j, y in enumerate(triples) if len(x & y) <= 1}
                             for x in triples]
                best = 0
                for size in range(len(triples) + 1):
                    for high in combinations(range(len(triples)), size):
                        if any(j in neighbors[i] for i, j in combinations(high, 2)):
                            continue
                        for caps in product((6, 10), repeat=size):
                            counts = [4] * len(triples)
                            for i, cap in zip(high, caps):
                                counts[i] = cap
                                for j in neighbors[i]:
                                    counts[j] = min(counts[j], int(cap == 6))
                            best = max(best, sum(counts))
                self.assertEqual(1 + width + 3 * comb(width, 2) + best, expected)


if __name__ == "__main__":
    unittest.main()
