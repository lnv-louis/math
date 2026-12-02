from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import subprocess

from verify import edges_of, polarity


def check(n, edges, saturated_expected=False):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    degree = list(map(len, adj))
    d = min(degree)
    j = n - d * d
    excess = [k - d for k in degree]
    defect = [set() for _ in range(n)]
    paths = []
    triangles = []
    pentagons = 0
    unsaturated = 0
    for u, v in combinations(range(n), 2):
        common = adj[u] & adj[v]
        assert len(common) <= 1
        if v in adj[u]:
            triangles.extend((u, v, w) for w in common if v < w)
            continue
        ends = [(a, b) for a in adj[u] for b in adj[a] & adj[v] if a != b]
        unsaturated += not ends
        if common:
            w, = common
            pentagons += sum(w not in (a, b) for a, b in ends)
        else:
            paths.append((len(ends), min(degree[u], degree[v])))
    for u, v in combinations(range(n), 2):
        if not adj[u] & adj[v]:
            defect[u].add(v)
            defect[v].add(u)

    assert not saturated_expected or not unsaturated
    D = sum(map(len, defect)) // 2
    T = len(triangles)
    assert D + sum(comb(k, 2) for k in degree) == comb(n, 2)
    assert D == len(edges) - 3 * T + len(paths)
    assert pentagons % 5 == 0
    P = (sum((degree[u] - 1) * (degree[v] - 1) for u, v in edges)
         - 3 * T - pentagons
         - 2 * sum(sum(degree[u] - 2 for u in tri) for tri in triangles))
    assert P == sum(k for k, _ in paths)
    assert all(k <= cap for k, cap in paths)
    assert P <= max(degree) * len(paths)
    if not unsaturated:
        assert len(paths) <= P

    forced = 0
    for u in range(n):
        s = sum(excess[v] for v in adj[u])
        assert len(defect[u]) == d + j - 1 - (d - 1) * excess[u] - s
        parity = (j - 1 - d * excess[u] - s) % 2
        nonadjacent = len(defect[u] - adj[u])
        assert nonadjacent >= parity and nonadjacent % 2 == parity
        forced += parity
    assert 2 * (D - len(edges) + 3 * T) >= forced

    if d >= 3 and 0 <= j < d - 1:
        high = {u for u in range(n) if excess[u]}
        assert all(excess[u] == 1 for u in high)
        assert all(len(adj[u] & high) <= j - (d % 2 == 0) for u in high)
        if j == 1 and d % 2 == 0:
            assert all(len(defect[u]) == 1 and defect[u] <= adj[u] - high for u in high)
            h = len(high)
            assert h * h + 3 * d * h <= d**3 + d
            assert 2 * D == n * d - 2 * d * h
    return not unsaturated, d


if __name__ == "__main__":
    for name, column in (("census.tsv", 5), ("filtered.tsv", 6), ("near-extremal.tsv", 3)):
        rows = Path(name).read_bytes().splitlines()[1:]
        for row in rows:
            check(*edges_of(row.split(b"\t")[column]), saturated_expected=True)
        print(f"{name}: checked {len(rows)} saturated witnesses.")
    for q in (2, 3, 4):
        check(*polarity(q), saturated_expected=True)
    print("Checked three polarity graphs.")

    total = saturated = 0
    for n in range(1, 11):
        for graph in subprocess.check_output(["geng", "-qcf", str(n)]).splitlines():
            maximal, d = check(*edges_of(graph))
            total += 1
            saturated += maximal
            if n == 9:
                assert d < isqrt(n)
    print(f"Orders 1–10: checked {total} connected C4-free graphs ({saturated} saturated).")
