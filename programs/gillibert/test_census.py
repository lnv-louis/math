import unittest
from collections import Counter

from check_census import edge, verify


class PrismCertificateTest(unittest.TestCase):
    def setUp(self):
        self.edges = {
            (0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (1, 4), (2, 5),
        }
        self.record = {
            "generators": [[1, 2, 0, 4, 5, 3], [3, 4, 5, 0, 1, 2]],
            "paths": [(2, [0, 1, 2, 5, 4, 3]), (1, [0, 3, 4, 1, 2, 5])],
        }

    def test_expand_certificate(self):
        self.assertEqual(verify(6, self.edges, self.record), (2, 2))
        expanded = Counter()
        for shift in range(3):
            for flip in range(2):
                perm = [((v // 3 + flip) % 2) * 3 + (v + shift) % 3 for v in range(6)]
                for w, path in self.record["paths"]:
                    for u, v in zip(path, path[1:]):
                        expanded[edge(perm[u], perm[v])] += w
        self.assertEqual(expanded, Counter({e: 10 for e in self.edges}))

    def test_reject_unbalanced_weights(self):
        _, path = self.record["paths"][0]
        self.record["paths"][0] = (1, path)
        with self.assertRaisesRegex(ValueError, "non-uniform orbit rates"):
            verify(6, self.edges, self.record)

    def test_reject_non_automorphism(self):
        self.record["generators"][0] = [1, 0, 2, 3, 4, 5]
        with self.assertRaisesRegex(ValueError, "generator does not preserve edges"):
            verify(6, self.edges, self.record)

    def test_reject_non_hamiltonian_walk(self):
        self.record["paths"][0][1][-1] = 0
        with self.assertRaisesRegex(ValueError, "not a vertex ordering"):
            verify(6, self.edges, self.record)


if __name__ == "__main__":
    unittest.main()
