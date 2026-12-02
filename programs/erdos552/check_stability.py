from collections import Counter
from itertools import combinations, product


WITNESSES = (
    (7, 43, 6, (29, 31, 34, 37, 39, 41, 42, 44, 45, 47, 50, 52, 54, 56)),
    (11, 111, 10, (0, 5, 8, 10, 12, 25, 26, 28, 42, 45, 55, 58, 61, 69, 77,
                   94, 105, 111, 121, 125, 131, 132)),
)

ORDER43_FORWARD_NEIGHBORS = (
    (1, 2, 3, 4, 5, 6, 7, 8, 9, 10),
    (2, 11, 12, 13), (14, 15, 16), (4, 17, 18, 19), (20, 21, 22),
    (6, 23, 24, 25), (26, 27, 28), (8, 29, 30, 31), (32, 33, 34),
    (35, 36, 37, 38), (39, 40, 41, 42), (21, 28, 29, 37, 42),
    (20, 24, 26, 31, 35), (25, 27, 32, 41), (24, 29, 34, 38, 41),
    (18, 20, 28, 33), (26, 30, 36, 40), (24, 27, 36, 42),
    (19, 25, 28, 34, 40), (26, 32, 38), (31, 42), (23, 26, 39),
    (27, 30, 33, 38), (25, 31, 33, 39), (29,), (30,), (30, 35, 41),
    (28, 31, 32), (29,), (30,), (), (), (37, 39), (41,), (35, 40),
    (37,), (38, 40), (42,), (), (40,), (), (42,), (),
)


def check_witness(r, order, degree, deleted):
    points = [(1, x, y) for x, y in product(range(r), repeat=2)]
    points += [(0, 1, y) for y in range(r)] + [(0, 0, 1)]
    assert len(set(deleted)) == len(deleted) and all(0 <= i < len(points) for i in deleted)
    points = [p for i, p in enumerate(points) if i not in deleted]
    assert len(points) == order
    neighbors = [set() for _ in points]
    for (i, (x, y, z)), (j, (a, b, c)) in combinations(enumerate(points), 2):
        if (x * c + z * a - 2 * y * b) % r == 0:
            neighbors[i].add(j)
            neighbors[j].add(i)
    degrees = Counter(map(len, neighbors))
    assert min(degrees) == degree
    assert all(len(a & b) <= 1 for a, b in combinations(neighbors, 2))
    print(f'PG(2,{r}): order {order}, minimum degree {degree}, C4-free, '
          f'degree counts {sorted(degrees.items())}')


def check_noncompletion():
    order = 43
    rows = ORDER43_FORWARD_NEIGHBORS
    assert len(rows) == order
    neighbors = [set() for _ in rows]
    for u, row in enumerate(rows):
        for v in row:
            assert u < v < order and v not in neighbors[u]
            neighbors[u].add(v)
            neighbors[v].add(u)
    degrees = Counter(map(len, neighbors))
    assert min(degrees) == 5 and len(neighbors[0]) == max(degrees) == 10
    assert all(len(a & b) <= 1 for a, b in combinations(neighbors, 2))
    covered = set().union(*(neighbors[u] - {0} for u in neighbors[0]))
    assert set(range(1, order)) - covered == {9, 10}
    print(f'Order {order}: {sum(map(len, rows))} edges, C4-free, '
          f'degree counts {sorted(degrees.items())}, root two-step coverage {len(covered)}')


if __name__ == '__main__':
    for witness in WITNESSES:
        check_witness(*witness)
    check_noncompletion()
