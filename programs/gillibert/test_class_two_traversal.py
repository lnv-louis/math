from itertools import product
from math import gcd
import unittest


def rank_two_step(p, twist, g, dx=0, dy=0, di=0):
    x, y, u, v, i = g
    carry, j = divmod(i + di, p)
    return ((x + dx) % p, (y + dy) % p,
            (u + i * dx + carry * twist[0]) % p,
            (v + i * dy + carry * twist[1]) % p, j)


def rank_two_coset(p, g):
    x, y, u, v, i = g
    return (i, (u - i * x) % p, (v - i * y) % p)


class ClassTwoTraversalTest(unittest.TestCase):
    def test_fixed_displacement_misses_cosets(self):
        p = 3
        for dx, dy in product(range(p), repeat=2):
            g = (0,) * 5
            reached = {g}
            todo = [g]
            while todo:
                g = todo.pop()
                for eps, eta in product((1, -1), repeat=2):
                    h = rank_two_step(p, (0, 0), g, eps * dx, eps * dy, eta)
                    if h not in reached:
                        reached.add(h)
                        todo.append(h)
            self.assertLessEqual(len({rank_two_coset(p, g) for g in reached}), p**2)

    def test_cyclic_defect_with_carry(self):
        for q, r, twist in ((3, 3, 0), (9, 3, 1), (9, 9, 3), (27, 9, 0)):
            with self.subTest(q=q, r=r, twist=twist):
                blocks = gcd(r, twist)
                size = q * r // blocks
                signs = ([1] * (size - 1) + [-1]) * blocks
                i = x = w = 0
                cosets = set()
                for t, eta in enumerate(signs):
                    cosets.add((i, (w - i * x) % r))
                    if t == q * r - 1:
                        self.assertNotEqual(i % 3, 0)
                    x = (x + eta) % r
                    carry, j = divmod(i + eta, q)
                    w = (w + i * eta + carry * twist) % r
                    i = j
                self.assertEqual(len(cosets), q * r)

    def test_flexible_blocks_give_hamiltonian_paths(self):
        for p in (3, 5):
            for twist in ((0, 0), (1, 0), (1, 1)):
                with self.subTest(p=p, twist=twist):
                    sweep = [1] * p**2 if twist[1] else ([1] * (p - 1) + [-1]) * p
                    g = (0,) * 5
                    vertices = set()
                    cosets = set()
                    for t, eta in enumerate(sweep * p):
                        i, level, coarse = rank_two_coset(p, g)
                        cosets.add((i, level, coarse))
                        self.assertEqual(level, t // p**2)
                        carry = (i + eta) // p
                        target = ((t + 1) // p**2) % p
                        dx = (eta * (level + carry * twist[0] - target) - g[0]) % p
                        # p line directions can realize every total x-displacement.
                        plus = next(k for k in range(p) if (p - 2 * k) % p == dx)
                        for row in range(p):
                            vertices.add(g)
                            for _ in range(p - 1):
                                g = rank_two_step(p, twist, g, dx=1 if row < plus else -1)
                                vertices.add(g)
                            if row < p - 1:
                                g = rank_two_step(p, twist, g, dy=-eta)
                        if t < p**3 - 1:
                            g = rank_two_step(p, twist, g, di=eta)
                    self.assertEqual(len(cosets), p**3)
                    self.assertEqual(len(vertices), p**5)
