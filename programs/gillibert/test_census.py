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


class MixedGeneratorCertificateTest(unittest.TestCase):
    def test_balanced_profiles(self):
        for n, rotations, reflections, zigzag in [
            (8, (1, 3), (0, 2), True),
            (5, (1,), (0, 1, 2), False),
        ]:
            with self.subTest(n=n, zigzag=zigzag):
                self.check_profiles(n, rotations, reflections, zigzag)

    def check_profiles(self, n, rotations, reflections, zigzag):
        x = range(n)
        edges = {edge(b * n + i, b * n + (i + d) % n)
                 for d in rotations for b in range(2) for i in x}
        edges.update((i, n + (i + a) % n) for a in reflections for i in x)
        low = [[i * d % n for i in x] + [n + (i * d + a - d) % n for i in x]
               for d in rotations for a in reflections]
        high = []
        if zigzag:
            for d in rotations:
                for a in reflections:
                    path = []
                    for i in x:
                        rung = [i * d % n, n + (i * d + a) % n]
                        path.extend(rung if i % 2 == 0 else reversed(rung))
                    high.append(path)
            h = n
        else:
            for a, b in zip(reflections, reflections[1:] + reflections[:1]):
                cycle = [v for i in x for v in (i * (a - b) % n, n + (i * (a - b) + a) % n)]
                high.extend(cycle[j:] + cycle[:j] for j in range(2 * n))
            h = 2 * n - 1
        degree = 2 * len(rotations) + len(reflections)
        target = (2 * n - 1) * len(reflections)
        u, v = degree * h - target, target - degree
        record = {
            "generators": [[b * n + (i + 1) % n for b in range(2) for i in x],
                           [(1 - b) * n + (-i) % n for b in range(2) for i in x]],
            "paths": [(u * len(high), path) for path in low]
            + [(v * len(low), path) for path in high],
        }
        self.assertEqual(verify(2 * n, edges, record),
                         (len(rotations) + len(reflections), len(low) + len(high)))


if __name__ == "__main__":
    unittest.main()
