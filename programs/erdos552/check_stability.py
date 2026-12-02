from collections import Counter
from itertools import combinations, product


WITNESSES = (
    (7, 43, 6, (29, 31, 34, 37, 39, 41, 42, 44, 45, 47, 50, 52, 54, 56)),
    (11, 111, 10, (0, 5, 8, 10, 12, 25, 26, 28, 42, 45, 55, 58, 61, 69, 77,
                   94, 105, 111, 121, 125, 131, 132)),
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


if __name__ == '__main__':
    for witness in WITNESSES:
        check_witness(*witness)
