from itertools import product
import unittest

from search_small_cayley import cayley_edges, check_family
from test_prime_fourth import closure, trace


def multiply(p, power, twist, g, h):
    x, y, z, i = g
    a, b, c, j = h
    return (
        (x + a) % p,
        (y + b + i * a) % p,
        (z + c + i * b + i * (i - 1) // 2 * a
         + power * ((x + a) // p) + twist * ((i + j) // p)) % p,
        (i + j) % p,
    )


def sparse_cycle(table, a, b):
    inv = [row.index(0) for row in table]
    difference = table[b][inv[a]]
    conjugates = [table[table[g][difference]][inv[g]] for g in range(len(table))]
    subgroup = frozenset({0})
    stages = []
    for _ in range(4):
        for g, d in enumerate(conjugates):
            if d not in subgroup and all(
                table[table[d][h]][inv[d]] in subgroup for h in subgroup
            ):
                upper = closure(table, [*subgroup, d])
                stages.append((subgroup, upper, g))
                subgroup = upper
                break
        else:
            break
    assert all(d in subgroup for d in conjugates)

    start = 0
    word = [a] * (len(table) // len(subgroup))
    for lower, upper, witness in reversed(stages):
        vertices = [table[start][v] for v in trace(table, word)[:-1]]
        i = next(i for i, v in enumerate(vertices) if table[witness][inv[v]] in upper)
        rotated = word[i:] + word[:i]
        q = len(upper) // len(lower)
        for first in (rotated[0], b if rotated[0] == a else a):
            candidate = [first] + rotated[1:]
            voltage = table[table[witness][trace(table, candidate)[-1]]][inv[witness]]
            if len(closure(table, [*lower, voltage])) == len(upper):
                word = candidate * q
                start = witness
                break
        else:
            raise AssertionError("no generator voltage")
    return word


def lifted_path(p, twist, signs, b, linear=False):
    half = pow(2, -1, p)
    one = (0, 0, 0, 0)
    # The inside word has displacement delta=(1,0,0,0).
    h1 = (0, 0, 1, 0) if linear else (0, 1, (-b - half) % p, 0)
    h2 = (p - 1, 0, 0, 0)

    def mul(g, h):
        return multiply(p, 0, twist, g, h)

    block = ([h1] * (p - 1) + [h2]) * (p - 1) + [h1] * (p - 1)
    reverse = [tuple(-x % p for x in s) for s in reversed(block)]
    path = [one]
    for sign in [*signs, None]:
        for step in reverse if sign is not None and sign >= 2 else block:
            path.append(mul(path[-1], step))
        if sign is not None:
            path.append(mul(path[-1], (0, 0, 0, 1 if sign % 2 == 0 else p - 1)))
    return path


class PrimeFourthMaximalTest(unittest.TestCase):
    def test_sparse_cycles_give_fair_two_color_paths(self):
        p = 3
        elements = list(product(range(p), repeat=4))
        index = {v: i for i, v in enumerate(elements)}
        a, b = index[1, 0, 0, 0], index[0, 0, 0, 1]
        for power, twist in [(0, 0), (1, 0), (2, 0), (2, 1)]:
            with self.subTest(power=power, twist=twist):
                table = [[index[multiply(p, power, twist, g, h)] for h in elements]
                         for g in elements]
                paths = []
                for main, other in [(a, b), (b, a)]:
                    cycle = sparse_cycle(table, main, other)
                    walk = trace(table, cycle)
                    self.assertEqual(walk[-1], 0)
                    self.assertEqual(len(set(walk[:-1])), p**4)
                    self.assertLessEqual(cycle.count(other), p**3 + p**2 + p)
                    cut = cycle.index(other)
                    word = cycle[cut + 1:] + cycle[:cut]
                    paths.append((word.count(main) - word.count(other), trace(table, word)))
                colors = cayley_edges(table, [a, b, table[a].index(0), table[b].index(0)])
                check_family(table, colors, [(paths[1][0], paths[0][1]),
                                              (paths[0][0], paths[1][1])])

    def test_linear_splice_with_nontrivial_c_power(self):
        for p in (3, 5, 7):
            signs = ([0] * (p - 1) + [3]) * p
            path = lifted_path(p, 1, signs[:-1], 0, linear=True)
            self.assertEqual(len(path), p**4)
            self.assertEqual(len(set(path)), p**4)

    def test_quadratic_sweeps_and_exceptional_word(self):
        cases = [
            (3, 0, 2, {0, 1, 2}), (5, 1, 0, {0, 1}), (7, 0, 0, {0, 1}),
            (11, 0, 1, set()), (13, 0, 0, {0, 1, 2}),
        ]
        for p, b, twist, flips in cases:
            with self.subTest(p=p, b=b, twist=twist, flips=flips):
                signs = [2 if j in flips else 0 for j in range(p)] * p
                path = lifted_path(p, twist, signs[:-1], b)
                self.assertEqual(len(path), p**4)
                self.assertEqual(len(set(path)), p**4)

        signs = [0, 0, 0, 0, 2, 0, 0, 0, 3, 3, 1, 0, 1, 1, 1, 3, 1, 2, 0, 2, 3, 0, 2, 1]
        path = lifted_path(5, 0, signs, 0)
        self.assertEqual(len(path), 625)
        self.assertEqual(len(set(path)), 625)
