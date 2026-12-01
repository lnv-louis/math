from fractions import Fraction
from itertools import product
import unittest

from search_small_cayley import cayley_edges, check_family


def model(p):
    elements = list(product(range(p), repeat=4))
    index = {v: i for i, v in enumerate(elements)}
    table = [
        [index[((x + a) % p, (y + b) % p, (z + c + x * b) % p, (d + e) % p)]
         for a, b, c, e in elements]
        for x, y, z, d in elements
    ]
    return index, table


def trace(table, word):
    path = [0]
    for step in word:
        path.append(table[path[-1]][step])
    return path


def closure(table, generators):
    seen, pending = {0}, [0]
    while pending:
        u = pending.pop()
        for s in generators:
            v = table[u][s]
            if v not in seen:
                seen.add(v)
                pending.append(v)
    return seen


class PrimeFourthTraversalTest(unittest.TestCase):
    def test_lifted_heisenberg_families(self):
        for p in (3, 5):
            index, table = model(p)
            u, v = index[1, 0, 0, 0], index[0, 1, 0, 0]
            if p == 3:
                word = "uuvuuvuuVuuvuuVUUVuuVuuvuu"
            else:
                row = "u" * (p - 2) + "v" + ("u" * (p - 1) + "v") * (p - 1)
                word = (row + "v") * (p - 1) + row
            heavy, light = p * word.lower().count("u"), p * word.lower().count("v")
            target = Fraction(p**4 - 1, 3)
            for x in (0, 1):
                with self.subTest(p=p, third_x=x):
                    s = [u, v, index[x, 1, 0, 1]]
                    inverse = [table[g].index(0) for g in s]
                    colors = cayley_edges(table, s + inverse)
                    choices = [(0, 1), (1, 2), (2, 0)] if x else [
                        (0, 1), (0, 2), (1, 0), (2, 0)]
                    family = []
                    for i, j in choices:
                        k = 3 - i - j
                        steps = dict(zip("uvUV", (s[i], s[j], inverse[i], inverse[j])))
                        block = [steps[c] for c in word]
                        path = trace(table, (block + [s[k]]) * (p - 1) + block)
                        weight = 1 if x else 3 * (target - light if i == 0 else heavy - target)
                        self.assertGreater(weight, 0)
                        self.assertEqual(int(weight), weight)
                        family.append((int(weight), path))
                    check_family(table, colors, family)

    def test_only_essential_deletion_generates_nonabelian_inside_group(self):
        index, table = model(3)
        u, v = index[1, 0, 0, 0], index[0, 1, 0, 0]
        mixed = index[1, 0, 0, 1]
        colors = [u, v, table[u][v], mixed]
        self.assertEqual(len(closure(table, colors)), 81)
        self.assertEqual(
            [len(closure(table, colors[:i] + colors[i + 1:])) for i in range(4)],
            [81, 81, 81, 27],
        )
        self.assertNotEqual(table[u][v], table[v][u])
        self.assertEqual(len(closure(table, [u, mixed])), 9)
        self.assertEqual(len(closure(table, [v, mixed])), 27)
        self.assertEqual(len(closure(table, [table[u][v], mixed])), 27)
        stride = table[table[u][u]][v]
        self.assertEqual(trace(table, [stride] * 3)[-1], 0)
