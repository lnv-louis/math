from itertools import combinations, product
from math import isqrt, prod, sqrt


def polarity(p):
    points = [(1, x, y) for x, y in product(range(p), repeat=2)]
    points += [(0, 1, x) for x in range(p)] + [(0, 0, 1)]
    closed = [{j for j, (a, b, c) in enumerate(points) if (x*c + y*b + z*a) % p == 0}
              for x, y, z in points]
    for i, j in combinations(range(len(points)), 2):
        assert len(closed[i] & closed[j]) == 1
    assert all(len(row) == p + 1 for row in closed)
    return points, closed, [row - {i} for i, row in enumerate(closed)]


def check_induced(p, closed, graph, keep):
    m = len(keep)
    degree = min(len(graph[i] & keep) for i in keep)
    incidences = sum(len(closed[i] & keep) for i in keep)
    v = len(graph)
    bound = (p + 1) * m / v + sqrt(p) * (1 - m / v)
    assert degree <= incidences / m <= bound + 1e-10
    return degree


def prime_power(n):
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
    return n > 1


def main():
    windows = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 67):
        points, closed, graph = polarity(p)
        vertices = set(range(len(graph)))
        pole = points.index((1, 0, 0))
        tangent = [pole] + sorted(closed[pole] - {pole})
        for t in range(1, p + 2):
            keep = vertices - set(tangent[:t])
            assert check_induced(p, closed, graph, keep) >= p - 1
            n = p*p + 2 - t
            assert max(len(keep) - 1 - len(graph[i] & keep) for i in keep) < n
            windows += 1
        if p <= 3:
            for m in range(1, len(vertices) + 1):
                for keep in combinations(vertices, m):
                    check_induced(p, closed, graph, set(keep))
    moduli = [2*3, 5*7, 11*13, 17*19, 23*29, 31*37]
    modulus = prod(moduli)
    left = sum(-i * (modulus // d) * pow(modulus // d, -1, d)
               for i, d in enumerate(moduli)) % modulus + modulus
    assert all(not prime_power(left + i) for i in range(len(moduli)))
    print(f"Verified projective incidence identity for 9 prime orders and {windows} tangent deletions.")
    print("Verified spectral bound on all 8318 nonempty induced subsets for q=2,3.")
    print(f"Verified prime-power-free interval [{left}, {left + len(moduli) - 1}].")


if __name__ == "__main__":
    main()
