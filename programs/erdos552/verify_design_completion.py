from itertools import combinations

from verify import polarity
from verify_degree_six import witnesses
from verify_spectral import components


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def check_loops(adj, q):
    n = q*q + q + 1
    assert len(adj) == n and {len(row) for row in adj} <= {q, q + 1}
    low = {u for u in range(n) if len(adj[u]) == q}
    pairs = list(combinations(range(n), 2))
    defects = sum(not adj[u] & adj[v] for u, v in pairs)
    assert defects == q * len(low)
    internal = sum(v in adj[u] for u, v in combinations(low, 2))
    touches_triangle = any(adj[u] & adj[v] for u in low for v in adj[u])
    looped = [row | ({u} if u in low else set()) for u, row in enumerate(adj)]
    assert all(len(row) == q + 1 for row in looped)
    plane = all(len(looped[u] & looped[v]) == 1 for u, v in pairs)
    assert plane == (internal == 0 and not touches_triangle)
    print(f"N={n}: loop completion {'succeeds' if plane else 'fails'}; "
          f"{internal} edges among degree-{q} vertices.")
    return plane


if __name__ == "__main__":
    for q in (2, 3, 4):
        assert check_loops(adjacency(*polarity(q)), q)
    for n, edges in witnesses():
        if n == 36:
            adj = adjacency(n, edges)
            assert all(len(row) == 6 for row in adj)
            defect = [{v for v in range(n) if v != u and not adj[u] & adj[v]}
                      for u in range(n)]
            assert all(len(row) == 5 for row in defect)
            assert list(components(defect)) == [set(range(n))]
            print("N=36: 6-regular witness has a connected 5-regular defect graph.")
        elif n == 43:
            assert not check_loops(adjacency(n, edges), 6)
            break
