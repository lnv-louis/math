from itertools import combinations
from math import gcd
from pathlib import Path

from verify import edges_of, polarity
from verify_spectral import spanning_trees


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(a & b) <= 1 for a, b in combinations(adj, 2))
    return adj


def determinant(matrix):
    sign, divisor = 1, 1
    for k in range(len(matrix) - 1):
        row = next((i for i in range(k, len(matrix)) if matrix[i][k]), None)
        if row is None:
            return 0
        if row != k:
            matrix[k], matrix[row] = matrix[row], matrix[k]
            sign = -sign
        pivot = matrix[k][k]
        for i in range(k + 1, len(matrix)):
            for j in range(k + 1, len(matrix)):
                value = pivot * matrix[i][j] - matrix[i][k] * matrix[k][j]
                assert value % divisor == 0
                matrix[i][j] = value // divisor
        divisor = pivot
    return sign * matrix[-1][-1]


def check_regular(n, edges):
    adj = adjacency(n, edges)
    d, = set(map(len, adj))
    offset = n - d * d
    defect = [{v for v in range(n) if u != v and not adj[u] & adj[v]} for u in range(n)]
    r, = set(map(len, defect))
    # Matrices on the integral basis e_i - e_(n-1) of the sum-zero space.
    a = [[int(v in adj[u]) - int(n - 1 in adj[u]) for v in range(n - 1)]
         for u in range(n - 1)]
    lap = [[(r - offset) * (u == v) - int(v in defect[u]) + int(n - 1 in defect[u])
            for v in range(n - 1)] for u in range(n - 1)]
    square = determinant(a)**2
    assert determinant(lap) == square
    trees = spanning_trees(defect, set(range(n)))
    assert n * trees % offset == square % offset
    if gcd(d, offset) == 1:
        assert trees % offset in {x * x % offset for x in range(offset)}
    print(f"N={n}, j={offset}: shifted determinant {square}, defect tree count {trees}.")


def check_polarity(q):
    n, edges = polarity(q)
    adj = adjacency(n, edges)
    axes = {0, q * q, n - 1}
    assert all(axes - {u} <= adj[u] for u in axes)
    for removed in (set(), {0}, axes):
        assert min(len(adj[u] - removed) for u in range(n) if u not in removed) == q
    print(f"q={q}: minimum degree {q} after deleting 0, 1, or 3 axes.")
    return adj


def check_contrasts(adj, d):
    free = {u for u, a in enumerate(adj)
            if all(a & b for v, b in enumerate(adj) if u != v)}
    u, v = next((u, v) for u, v in combinations(sorted(free), 2) if v not in adj[u])
    low = set(range(len(adj))) - {u, v}
    assert len(adj[u]) == len(adj[v]) == d + 1 and len(adj[u] & adj[v]) == 1
    x = {w: int(w in adj[u]) - int(w in adj[v]) for w in low}
    for w in low:
        assert len(adj[u] & adj[w]) == len(adj[v] & adj[w]) == 1
        assert sum(x[z] for z in adj[w] & low) == 0
        assert (sum(x[z] for z in low if z != w and not adj[w] & adj[z])
                == (len(adj[w]) - 1 - d) * x[w])
    assert sum(x[w] for w in adj[u]) == d
    assert sum(x[w] for w in adj[v]) == -d
    print(f"q={d}: checked adjacency and defect action on a high-vertex contrast.")


def check_even_polarity(q):
    n, edges = polarity(q)
    adj = adjacency(n, edges)
    absolute = {u for u in range(n) if len(adj[u]) == q}
    nucleus, = (u for u in range(n) if adj[u] == absolute)
    a = min(absolute)
    exterior = sorted(adj[a] - {nucleus})
    assert len(exterior) == q - 1
    for t in range(1, q + 1):
        removed = {a, *exterior[:t - 1]}
        remaining = [len(adj[u] - removed) for u in range(n) if u not in removed]
        assert min(remaining) == q
    assert set(remaining) == {q}
    print(f"q={q}: minimum degree {q} at each t=1,...,{q}; regular at N={q * q + 1}.")


if __name__ == "__main__":
    for row in Path("near-extremal.tsv").read_bytes().splitlines()[1:]:
        order, _, _, graph6 = row.split()
        if 17 <= int(order) <= 20:
            check_regular(*edges_of(graph6))
    for prime in (3, 7, 11):
        graph = check_polarity(prime)
        if prime == 7:
            check_contrasts(graph, prime)
    for even in (2, 4):
        check_even_polarity(even)
