from itertools import combinations
from math import isqrt, prod
from pathlib import Path

from verify import edges_of


def components(adj):
    left = set(range(len(adj)))
    while left:
        part = {min(left)}
        while (expanded := part.union(*(adj[v] for v in part))) != part:
            part = expanded
        left -= part
        yield part


def spanning_trees(adj, part):
    vertices = sorted(part)[:-1]
    minor = [[len(adj[u]) if u == v else -int(v in adj[u]) for v in vertices]
             for u in vertices]
    previous_pivot = 1
    for k in range(len(minor) - 1):
        pivot = minor[k][k]
        assert pivot > 0
        for i in range(k + 1, len(minor)):
            for j in range(k + 1, len(minor)):
                value = pivot * minor[i][j] - minor[i][k] * minor[k][j]
                assert value % previous_pivot == 0
                minor[i][j] = value // previous_pivot
        previous_pivot = pivot
    return minor[-1][-1] if minor else 1


def check(graph6):
    n, edges = edges_of(graph6)
    adj, defect = [set() for _ in range(n)], [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    d, = {len(s) for s in adj}
    trace4 = sum(len(s) ** 2 for s in adj)
    for u, v in combinations(range(n), 2):
        common = len(adj[u] & adj[v])
        assert common <= 1
        trace4 += 2 * common**2
        if common == 0:
            defect[u].add(v)
            defect[v].add(u)
    assert trace4 == n * d * (2 * d - 1)
    parts = list(components(defect))
    sizes = [len(p) for p in parts]
    quotient = []
    for part in parts:
        row, = {tuple(len(adj[v] & other) for other in parts) for v in part}
        quotient.append(row)
    for i, row in enumerate(quotient):
        for j, column in enumerate(zip(*quotient)):
            assert sum(x * y for x, y in zip(row, column)) == (d * d - n) * (i == j) + sizes[j]
    if n == d * d:
        trees = [spanning_trees(defect, part) for part in parts]
        count = prod(size * trees_in_part for size, trees_in_part in zip(sizes, trees))
        assert isqrt(count)**2 == count
        print(f"N={n}: defect component tree counts {trees}; square product {count}.")
    else:
        trees = None
    print(f"N={n}: defect component orders {sizes}, trace(A^4)={trace4}.")
    return sizes, trees


def verify():
    census = Path("census.tsv").read_bytes().splitlines()[1:]
    graph6, = (row.split()[5] for row in census if row.startswith(b"15\t"))
    assert check(graph6)[0] == [6, 6, 3]
    for row in Path("near-extremal.tsv").read_bytes().splitlines()[1:]:
        order, _, _, graph6 = row.split()
        n = int(order)
        if n == 16:
            assert check(graph6) == ([8, 8], [392, 392])
        elif 17 <= n <= 20:
            assert check(graph6)[0] == [n]
    prism = [{8 * (u // 8) + (u + 1) % 8, 8 * (u // 8) + (u - 1) % 8, u ^ 8}
             for u in range(16)]
    count = spanning_trees(prism, set(range(16)))
    assert count == 150528 and isqrt(count)**2 != count
    print(f"8-prism: {count} spanning trees, nonsquare.")


if __name__ == "__main__":
    verify()
