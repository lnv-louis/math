from math import isqrt
from pathlib import Path

from verify import check_graph, edges_of


def verify():
    # Boza, Section 3, arXiv:2409.12770.
    ramsey = {17: 22, 18: 23, 19: 24, 25: 31, 26: 32, 27: 33, 28: 35}
    orders = []
    for row in Path("late_windows.tsv").read_bytes().splitlines()[1:]:
        *fields, graph6 = row.split()
        n, root, degree, deficit, star, m = map(int, fields)
        order, edges = edges_of(graph6)
        assert order == n and len(edges) == m and root == isqrt(n)
        assert check_graph(n, edges) == (True, degree)
        assert degree == n - star - 1 and ramsey[star] <= n
        assert deficit == root - degree
        orders.append(n)
        print(f"N={n}: verified saturated witness and cited upper bound give "
              f"maximum minimum degree {degree}, deficit {deficit}.")
    assert orders == [22, 23, 24, 31, 32, 33, 34, 35]


if __name__ == "__main__":
    verify()
