from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt
from pathlib import Path

from verify import check_graph, edges_of


def cayley48():
    vertices = list(product(range(8), range(2), range(3)))
    generators = [(0, 1, 0), (1, 0, 0), (7, 0, 0), (1, 1, 1),
                  (5, 1, 2), (6, 1, 1), (6, 1, 2)]
    return [{vertices.index(((a + 3**b*x) % 8, (b + y) % 2, (c + z) % 3))
             for x, y, z in generators} for a, b, c in vertices]


def hoffman_singleton():
    vertices = list(product(range(2), range(5), range(5)))
    return [{j for j, (s, h, k) in enumerate(vertices)
             if (r == s and g == h and (k - i) % 5 in {r + 1, 4 - r})
             or (r == 0 and s == 1 and (k - i - g*h) % 5 == 0)
             or (r == 1 and s == 0 and (i - k - g*h) % 5 == 0)}
            for r, g, i in vertices]


def saturate(adj, removed):
    vertices = sorted(set(range(len(adj))) - set(removed))
    original = [adj[v] for v in vertices]
    adj = [{i for i, w in enumerate(vertices) if w in row} for row in original]
    assert all(len(a & b) <= 1 for a, b in combinations(adj, 2))
    pairs = list(combinations(range(len(adj)), 2))
    for u, v in pairs:
        if v not in adj[u] and not any(adj[w] & adj[v] for w in adj[u]):
            adj[u].add(v)
            adj[v].add(u)
    return len(adj), {(u, v) for u, v in pairs if v in adj[u]}


def nonnegative(coeffs, a, b, depth=12):
    n = len(coeffs) - 1
    powers = [sum(coeffs[j] * comb(j, i) * a**(j-i) * (b-a)**i
                  for j in range(i, n+1)) for i in range(n+1)]
    if all(sum(powers[i] * Fraction(comb(k, i), comb(n, i))
               for i in range(k+1)) >= 0 for k in range(n+1)):
        return True
    mid = (a+b)/2
    return depth > 0 and (nonnegative(coeffs, a, mid, depth-1)
                          and nonnegative(coeffs, mid, b, depth-1))


def verify_order46_dual():
    scale = 10**6
    p = [555946, 390143, -16348, -43595, 1216, 2115]
    q = [459756, 395916, 11122, -45053, -812, 2200]
    t, end = Fraction(433, 250), Fraction(3)
    assert t*t < 3
    assert nonnegative(p, -end, -t)
    assert nonnegative([p[0] - scale, *p[1:]], t, end)
    assert nonnegative([-x for x in q], -end, -t)
    assert nonnegative([scale - q[0], *(-x for x in q[1:])], t, end)
    lower = Fraction(sum(x*y for x, y in zip(q, [45, -7, 273, -67, 1785, -615])), scale)
    upper = Fraction(sum(x*y for x, y in zip(p, [45, -7, 273, -67, 1785, -523])), scale)
    assert 21 < lower <= upper < 22
    print(f"N=46: exact spectral certificate forces {lower} <= positive count <= {upper}.")


def witnesses():
    for row in Path(__file__).with_name("degree_six.tsv").read_bytes().splitlines()[1:]:
        expected, graph6 = row.split()
        n, edges = edges_of(graph6)
        assert n == int(expected)
        yield n, edges
    adj = cayley48()
    deletions = {
        40: (4, 9, 10, 14, 20, 23, 26, 27),
        41: (4, 9, 10, 14, 20, 26, 27),
        42: (3, 4, 14, 17, 20, 21),
        43: (0, 1, 6, 11, 41),
        44: (5, 12, 15, 18),
        45: (5, 12, 18),
        46: (0, 3),
        47: (0,),
        48: (),
    }
    for n, removed in deletions.items():
        order, edges = saturate(adj, removed)
        assert order == n
        yield n, edges
    yield saturate(hoffman_singleton(), (0,))


if __name__ == "__main__":
    verify_order46_dual()
    orders = []
    for n, edges in witnesses():
        degree = 7 if n == 48 else 6
        assert check_graph(n, edges) == (True, degree)
        orders.append(n)
        print(f"N={n}: saturated minimum-degree-{degree} witness, "
              f"deficit {isqrt(n) - degree} with cited upper bound.")
    assert orders == list(range(36, 50))
