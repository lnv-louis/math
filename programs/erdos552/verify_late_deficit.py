from itertools import combinations, product
from pathlib import Path

from verify import edges_of, orthogonal


def looped_polarity(q):
    points = [(1, a, b) for a, b in product(range(q), repeat=2)]
    points += [(0, 1, b) for b in range(q)] + [(0, 0, 1)]
    return [{j for j, y in enumerate(points) if orthogonal(q, x, y)} for x in points]


def adjacency(n, edges):
    out = [set() for _ in range(n)]
    for u, v in edges:
        out[u].add(v)
        out[v].add(u)
    return out


def verify_core_bound():
    row = next(line for line in Path(__file__).with_name("late_windows.tsv").read_bytes().splitlines()
               if line.startswith(b"33\t"))
    n, edges = edges_of(row.split()[-1])
    graph = adjacency(n, edges)
    q = 5
    pol = looped_polarity(q)
    for t in range(3):
        old = set(range(len(pol)-t))
        new = set(range(n)) - old
        union = set().union(*(pol[v] for v in range(len(pol)-t, len(pol))))
        r = max(len((graph[x] & old) - pol[x]) for x in old)
        b = len(new)
        d, m = 2+b+r, q-b
        neighborhoods = [graph[v] & old for v in new]
        for hood in neighborhoods:
            h, k = len(hood), len(hood - union)
            counted = sum(len(pol[p] & hood)*(len(pol[p] & hood)-1)//2 for p in old)
            via_survivors = sum(bool(pol[x] & pol[y] & old) for x, y in combinations(hood, 2))
            assert k*(h-1) <= 2*counted == 2*via_survivors
            assert 2*counted <= (d+1)*((3+r)*h+b-1)
        total = sum(len(hood & union) for hood in neighborhoods)
        assert total <= len(union) + b*(b-1)//2
        if m >= 2:
            k_max = (d+1)*((3+r)*m+b-1)//(m-1)
            assert b*(m-k_max) <= total
    m = 19 - 2
    assert m > 5*(3*m+1)//(m-1)
    print("Checked the polarity-core counts on three labelings of the stored order-33 witness.")


def verify_two_polar_deletions():
    for r in (3, 4, 5, 7):
        pol = looped_polarity(r)
        u, v = [i for i, row in enumerate(pol) if i in row][:2]
        graph = [row - {i} for i, row in enumerate(pol)]
        assert u not in pol[v]
        second = [v, *sorted(pol[v] - pol[u] - {v})]
        assert len(second) == r
        for size in range(r+1):
            removed = pol[u] | set(second[:size])
            assert len(pol) - len(removed) == r*r-size
            assert min(len(row - removed) for i, row in enumerate(graph) if i not in removed) >= r-2
    print("Checked the two closed-neighborhood deletion bands for r=3,4,5,7.")


def multiply(x, y, r, modulus):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & r:
            x ^= modulus
    return z


def verify_radial():
    for r, modulus in ((16, 0b10011), (64, 0b1000011)):
        table = [[multiply(x, y, r, modulus) for y in range(r)] for x in range(r)]
        assert all(len(set(row)) == r for row in table[1:])
        inverse = [0] + [row.index(1) for row in table[1:]]
        points = [(x, y) for x, y in product(range(r), repeat=2) if x or y]
        graph = {}
        for x, y in points:
            if x:
                graph[x, y] = {(a, table[inverse[x]][1 ^ table[y][a]]) for a in range(r)}
            else:
                graph[x, y] = {(inverse[y], b) for b in range(r)}
        assert all(len(row) == r and p not in row and all(p in graph[v] for v in row)
                   for p, row in graph.items())
        for p, row in graph.items():
            reached = set()
            for v in row:
                endpoints = graph[v] - {p}
                assert not reached & endpoints
                reached.update(endpoints)
        q = r-2
        n = q*q+q+3
        radial = [(x, y) for x, y in points if x == 0 or y == 0 or x == y]
        removed = set(radial[:len(points)-n])
        degree = min(len(row - removed) for p, row in graph.items() if p not in removed)
        assert len(points) - len(removed) == n and degree >= q-1
        print(f"q={q}, N={n}: independently verified C4-free radial deletion of minimum degree {degree}.")


if __name__ == "__main__":
    verify_core_bound()
    verify_two_polar_deletions()
    verify_radial()
