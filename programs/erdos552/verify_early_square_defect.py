from itertools import combinations
from math import isqrt
from pathlib import Path

from verify import edges_of
from verify_above_polarity import noncyclic184
from verify_deficit_two_screen import gamma8
from verify_degree_six import witnesses


def check(n, edges, k):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    degree = list(map(len, adj))
    excess = [d - k for d in degree]
    assert min(excess) >= 0
    r = n - 1 - k * (k - 1)
    defect = [0] * n
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][i] = excess[i]
    for i, j in combinations(range(n), 2):
        common = len(adj[i] & adj[j])
        assert common <= 1
        if not common:
            m[i][j] = m[j][i] = -1
            defect[i] += 1
            defect[j] += 1
    b = list(map(sum, m))
    bsum = sum(b)
    for i, neighbors in enumerate(adj):
        assert defect[i] == r - (k - 1) * excess[i] - sum(excess[j] for j in neighbors)
        assert b[i] == sum(degree[j] for j in neighbors) - (n - 1 + k)
    budget = n * r - (2 * k - 1) * sum(excess)
    assert sum(defect) + sum(x * x for x in excess) == budget
    # Clear denominators in PMP by n².
    assert sum((n*n*m[i][j] - n*(b[i]+b[j]) + bsum)**2
               for i in range(n) for j in range(n)) == n*n * (
                   n*n*budget - 2*n*sum(x*x for x in b) + bsum*bsum)


if __name__ == "__main__":
    count = 0
    for path, column in (("census.tsv", 5), ("filtered.tsv", 6), ("near-extremal.tsv", 3)):
        for row in Path(__file__).with_name(path).read_bytes().splitlines()[1:]:
            n, edges = edges_of(row.split(b"\t")[column])
            if n >= 4:
                check(n, edges, isqrt(n) - 1)
                count += 1
    orders = []
    for n, edges in witnesses():
        if 36 <= n <= 42:
            check(n, edges, 6)
            check(n, edges, 5)
            orders.append(n)
    assert orders == list(range(36, 43))
    print(f"Checked projected defect moments on {count} stored small witnesses.")
    print("N=36..42: checked minimum-degree-six witnesses at every early offset.")
    adj = gamma8()
    for n in range(56, 64):
        vertices = list(range(63-n, 63))
        edges = {(i, j) for i, j in combinations(range(n), 2) if vertices[j] in adj[vertices[i]]}
        check(n, edges, 7)
    print("q=7: checked minimum degree at least 7 at every order 56..63, including N=58.")
    adj = noncyclic184()
    check(184, {(u, v) for u, row in enumerate(adj) for v in row if u < v}, 12)
    print("N=184: checked projected defect moments on the 12-regular witness.")
