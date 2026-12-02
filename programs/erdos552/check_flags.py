from fractions import Fraction
from itertools import combinations, permutations
from math import comb

from check_relaxations import profiles, second_moment_certificate


def pairs(size):
    return tuple(combinations(range(size), 2))


def subsets(items):
    return (frozenset(s) for k in range(len(items) + 1) for s in combinations(items, k))


def induced_four(order, degree):
    """Möbius inversion of the triangle-free regular forest moments."""
    p = Fraction(degree, order - 1)
    q = p * Fraction(degree - 1, order - 2)
    r = (degree * p - 2 * q) / (order - 3)
    star = q * Fraction(degree - 2, order - 3)
    path = q * Fraction(degree - 1, order - 3)
    moments = {}
    for edges in subsets(pairs(4)):
        degrees = sorted(sum(v in e for e in edges) for v in range(4))
        moments[edges] = {
            (0, 0, 0, 0): 1,
            (0, 0, 1, 1): p,
            (0, 1, 1, 2): q,
            (1, 1, 1, 1): r,
            (1, 1, 1, 3): star,
            (1, 1, 2, 2): path,
        }.get(tuple(degrees), 0)
    return {edges: sum((-1) ** (len(superset) - len(edges)) * moment
                       for superset, moment in moments.items() if edges <= superset)
            for edges in moments}


def marginal(distribution, pattern, size):
    known = frozenset(pairs(size))
    return sum(weight for graph, weight in distribution.items() if graph & known == pattern)


def flag(graph, v):
    return (int((0, v) in graph), int((1, v) in graph))


def check_flags(order, degree):
    distribution = induced_four(order, degree)
    cap = (order - 1) // (degree - 1)
    assert all(weight >= 0 for weight in distribution.values())
    assert sum(distribution.values()) == 1
    four_cycle = {(0, 1), (1, 2), (2, 3), (0, 3)}
    for graph, weight in distribution.items():
        assert not four_cycle <= graph or weight == 0
        for perm in permutations(range(4)):
            image = frozenset(tuple(sorted((perm[u], perm[v]))) for u, v in graph)
            assert weight == distribution[image]

    root = frozenset({(0, 1)})
    p = marginal(distribution, root, 2)
    q = sum(w for g, w in distribution.items() if {(0, 1), (0, 2)} <= g)
    r = sum(w for g, w in distribution.items() if {(0, 1), (2, 3)} <= g)
    assert p == Fraction(degree, order - 1)
    assert q == p * Fraction(degree - 1, order - 2)
    assert r == (degree * p - 2 * q) / (order - 3)
    assert p - 2 * q + r == second_moment_certificate(order, degree)
    regular = (degree, (degree,) + (0,) * (cap - degree), 0)
    assert regular in profiles(order, degree)
    assert order * comb(degree, 2) <= comb(order, 2)

    # Degree and codegree localizations on each fully specified triple.
    known = frozenset(pairs(3))
    for pattern in subsets(pairs(3)):
        extensions = [(g, w) for g, w in distribution.items() if g & known == pattern]
        mass = marginal(distribution, pattern, 3)
        for v in range(3):
            internal = sum(v in edge for edge in pattern) * mass
            outside = (order - 3) * sum(w for g, w in extensions if (v, 3) in g)
            assert internal + outside == degree * mass
        for a, b in pairs(3):
            c = 3 - a - b
            already = {(min(a, c), max(a, c)), (min(b, c), max(b, c))} <= pattern
            outside = (order - 3) * sum(w for g, w in extensions if {(a, 3), (b, 3)} <= g)
            assert already * mass + outside <= mass

    # With-replacement corrected two-root blocks, each certified by two outer products.
    flags = ((0, 0), (1, 0), (0, 1), (1, 1))
    free = order - 2
    psd_weights = []
    for adjacent in (0, 1):
        block = {g: w for g, w in distribution.items() if int((0, 1) in g) == adjacent}
        mass = sum(block.values())
        first = {a: sum(w for g, w in block.items() if flag(g, 2) == a) for a in flags}
        common = free * first[1, 1]
        weights = (mass - common, common)
        assert min(weights) >= 0
        psd_weights.append(weights)
        vectors = [(free - 2 * (degree - adjacent) + c, degree - adjacent - c,
                    degree - adjacent - c, c) for c in range(2)]
        for i, a in enumerate(flags):
            assert free * first[a] == sum(w * v[i] for w, v in zip(weights, vectors))
            for j, b in enumerate(flags):
                injective = sum(w for g, w in block.items() if flag(g, 2) == a and flag(g, 3) == b)
                corrected = (free - 1) * injective + (first[a] if a == b else 0)
                assert free * corrected == sum(w * v[i] * v[j] for w, v in zip(weights, vectors))
    return distribution, psd_weights


if __name__ == '__main__':
    # The 5-cycle gives an independent exact check of the induced-mass formulas.
    cycle = {tuple(sorted((v, (v + 1) % 5))) for v in range(5)}
    control = induced_four(5, 2)
    counts = dict.fromkeys(control, 0)
    for vertices in permutations(range(5), 4):
        graph = frozenset((a, b) for a, b in pairs(4)
                          if tuple(sorted((vertices[a], vertices[b]))) in cycle)
        counts[graph] += 1
    assert all(Fraction(count, 120) == control[g] for g, count in counts.items())
    check_flags(5, 2)
    print('5-cycle control: exact induced masses agree on all 120 ordered samples')

    distribution, weights = check_flags(92, 9)
    assert 92 * 9 // 2 <= 459
    support = [weight for weight in distribution.values() if weight > 0]
    print(f'Order 92: exact four-vertex flag SDP feasible; {len(support)} positive labelled patterns, '
          f'minimum positive mass {min(support)}')
    print('Exact PSD weights (no common neighbour, one common neighbour): '
          + '; '.join(', '.join(map(str, pair)) for pair in weights))
