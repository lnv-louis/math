from collections import defaultdict
from functools import cache
from itertools import combinations, product
from math import isqrt
from pathlib import Path

from construction_screen import lower_bound
from verify import polarity


@cache
def host(kind, q):
    if kind == "gamma":
        points = [(x, y) for x, y in product(range(q), repeat=2) if x or y]
        edges = {(i, j) for (i, (x, y)), (j, (a, b)) in combinations(enumerate(points), 2)
                 if (x*a - y*b) % q == 1}
        n = len(points)
    else:
        assert kind == "polarity"
        n, edges = polarity(q)
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    assert all(len(a & b) <= 1 for a, b in combinations(adj, 2))
    return adj


if __name__ == "__main__":
    bands = defaultdict(list)
    path = Path(__file__).with_name("degree_ten_twelve.tsv")
    for row in path.read_text().splitlines()[1:]:
        order, kind, prime, degree, indices = row.split()
        n, q, d = map(int, (order, prime, degree))
        adj = host(kind, q)
        removed = set() if indices == "-" else set(map(int, indices.split(",")))
        assert removed <= set(range(len(adj)))
        assert len(adj) - len(removed) == n
        actual = min(len(row - removed) for i, row in enumerate(adj) if i not in removed)
        assert actual >= d >= lower_bound(n)[0]
        bands[(isqrt(n), d)].append(n)
    assert bands == {
        (10, 9): list(range(100, 113)), (10, 10): list(range(113, 121)),
        (12, 10): [144], (12, 11): list(range(145, 159)), (12, 12): list(range(159, 169)),
    }
    for (d, lower), orders in sorted(bands.items()):
        print(f"N={orders[0]}..{orders[-1]}: checked {len(orders)} witnesses with "
              f"delta >= {lower}; deficit <= {d-lower}.")
