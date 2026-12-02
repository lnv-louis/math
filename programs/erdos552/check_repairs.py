import argparse
from itertools import combinations, product
from math import isqrt
from random import Random

from lower_envelope import lower_envelope, prime_powers


def obstructed(q, order, degree, removed):
    added = order - (q * q + q + 1) + removed
    core_degree = degree - added + 1
    absolutes = (1 + isqrt(1 + 8 * removed)) // 2
    if added <= 0 or core_degree - absolutes <= max(1, removed):
        return False
    capacity = next((k - 1 for k in range(2, min(added, core_degree + 1) + 1)
                     if k * core_degree - k * (k - 1) // 2 > q + 1), added)
    return added > removed * capacity


def audit():
    h = lower_envelope(8050)
    powers = [q for q in prime_powers(100) if q % 2]
    maxima = {}
    for lo, hi in ((110, 130), (1300, 1400), (7900, 8050)):
        counts = [0, 0]
        for n in range(lo, hi + 1):
            order, degree = n + h[n], h[n]
            q = max(q for q in powers if q * q + q + 1 < order)
            removed = 0
            while obstructed(q, order, degree, removed):
                removed += 1
            maxima[n] = (order, degree, q, removed - 1)
            counts[0] += removed >= 1
            counts[1] += removed >= 2
        print(f'Star indices {lo}..{hi}: intact smaller parent excluded at {counts[0]}; '
              f'all repairs through one deletion excluded at {counts[1]}')
    expected = {124: (134, 10, 11, 3), 126: (136, 10, 11, 2),
                1374: (1408, 34, 37, 14), 7968: (8050, 82, 89, 18)}
    for n, target in expected.items():
        assert maxima[n] == target
        order, degree, q, removed = target
        print(f'n={n}: N={order}, delta={degree}, q={q}, no repair with 0..{removed} deletions')


def sat_sample(seconds):
    from search_extension import extension
    from search_graph import solve, verified

    q = 11
    points = [(1, x, y) for x, y in product(range(q), repeat=2)]
    points += [(0, 1, y) for y in range(q)] + [(0, 0, 1)]
    base = []
    for (i, (x, y, z)), (j, (a, b, c)) in combinations(enumerate(points), 2):
        if (x * c + z * a - 2 * y * b) % q == 0:
            base.append((i, j))
    tangent = [i for i, point in enumerate(points) if point[0] == 0]
    rng = Random(552)
    for n, deleted in ((124, 4), (126, 3), (124, 6), (126, 5)):
        for pool in (tangent, range(len(points))):
            removed = rng.sample(pool, deleted)
            kept = {v: i for i, v in enumerate(v for v in range(len(points)) if v not in removed)}
            core = {(kept[i], kept[j]) for i, j in base if i in kept and j in kept}
            cnf, extract = extension(n + 10, 10, len(kept), core)
            status, model = solve(cnf, seconds, 'g4')
            label = 'SAT' if status else 'TIMEOUT' if status is None else 'UNSAT'
            print(f'n={n}, removed={sorted(removed)}: {label}', flush=True)
            if status:
                witness = extract(model)
                verified(n + 10, 10, witness)
                print(f'Verified witness: {witness}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--sat-seconds', type=float, help='also run the eight optional SAT cases')
    args = parser.parse_args()
    audit()
    if args.sat_seconds is not None:
        sat_sample(args.sat_seconds)
