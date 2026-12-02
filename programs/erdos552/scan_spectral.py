from collections import Counter
from math import isqrt

from check_spectral import cycle_norms, cycle_trace_obstruction
from lower_envelope import lower_envelope


def matching_trace_obstruction(order, degree):
    traces = {0}
    for square, multiplicity in ((degree - 2, order // 2 - 1), (degree, order // 2)):
        root = isqrt(square)
        if root * root != square:
            if multiplicity % 2:
                return True
        else:
            traces = {t + root * c for t in traces
                      for c in range(-multiplicity, multiplicity + 1, 2)}
    return -degree not in traces


def criterion(order, degree):
    if degree < 2:
        return 'degree below 2'
    r = order - 1 - degree * (degree - 1)
    if r < 0:
        return 'two-step bound'
    if r >= degree - 1:
        return 'regularity gate fails'
    if r == 0 and degree >= 3:
        return 'zero-defect trace'
    if r == 1 and matching_trace_obstruction(order, degree):
        return 'matching trace'
    if r == 2 and cycle_trace_obstruction(degree, cycle_norms(degree - 1, order)):
        return 'cycle trace'
    if (order, degree) == (46, 7):
        return 'order-46 Bernstein certificate'
    return 'unresolved regular case'


def scan(name, target, h):
    counts = Counter()
    successes = []
    overlap = 0
    for n in range(1, len(h)):
        order = target(n)
        degree = order - n
        outcome = criterion(order, degree)
        counts[outcome] += 1
        if outcome not in ('degree below 2', 'regularity gate fails', 'unresolved regular case'):
            assert order < n + isqrt(n) + (isqrt(n) ** 2 != n)
            assert h[n] <= degree
            successes.append(n)
        overlap += h[n] > degree
        if n in (83, 7968):
            r = order - 1 - degree * (degree - 1)
            cap = (order - 1) // (degree - 1)
            print(f'{name}, n={n}: N={order}, d={degree}, r={r}, degree cap={cap}; {outcome}')
    print(f'{name}: {dict(counts)}; envelope already above target at {overlap} indices')
    print(f'{name}: certified saving indices: {successes}')
    return successes


if __name__ == '__main__':
    controls = {(46, 7): 'order-46 Bernstein certificate', (59, 8): 'cycle trace',
                (93, 10): 'cycle trace', (13, 4): 'zero-defect trace',
                (14, 4): 'matching trace', (8, 3): 'unresolved regular case'}
    for (order, degree), expected in controls.items():
        result = criterion(order, degree)
        assert result == expected, (order, degree, result)
    print(f'{len(controls)} positive and non-exclusion controls checked')
    h = lower_envelope(10_000)
    assert not scan('requested floor minus one', lambda n: n + isqrt(n) - 1, h)
    assert not scan('largest strict target', lambda n: n + isqrt(n) - (isqrt(n) ** 2 == n), h)
