from itertools import combinations, permutations, product
from math import gcd

from polarity_check import polarity


def check_polarity():
    n_pairs = 0
    for q in (2, 3, 5, 7, 11, 13):
        points, closed, adj = polarity(q)
        for u, v in combinations(range(len(points)), 2):
            absolute_u = u in closed[u]
            absolute_v = v in closed[v]
            if absolute_u == absolute_v:
                assert len(adj[u] & adj[v]) == 1
            if q >= 3 and v not in adj[u]:
                assert any(adj[a] & adj[v] for a in adj[u])
            n_pairs += 1
    print(f"Checked intact-core pair constraints on {n_pairs} pairs over six prime fields.")


def check_composite_rings():
    checked = 0
    for n in range(4, 152):
        a = next((i for i in range(2, n) if gcd(i, n) > 1), None)
        if a is None:
            continue
        u, v = (1, 0), (1, a)
        common = [
            w for w in product(range(n), repeat=2)
            if w not in (u, v) and gcd(*w, n) == 1
            and all((x*w[1] + y*w[0]) % n == 1 for x, y in (u, v))
        ]
        assert len(common) == gcd(a, n) >= 2
        checked += 1
    print(f"Found explicit common-neighbor pairs for {checked} composite moduli.")


def check_sidon():
    s = (0, 1, 3, 9)
    differences = [u-v for u, v in permutations(s, 2)]
    assert len({d % 13 for d in differences}) == len(differences)
    assert (9-1) % 14 == (3-9) % 14
    print("Checked the order-13 Sidon set and its collision modulo 14.")


if __name__ == "__main__":
    check_polarity()
    check_composite_rings()
    check_sidon()
