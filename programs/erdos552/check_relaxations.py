from fractions import Fraction
from itertools import combinations
from math import comb, isqrt

from scipy.optimize import linprog

from lower_envelope import lower_envelope


def compositions(total, parts):
    if parts == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, parts - 1):
                yield (first, *rest)


def profiles(order, degree):
    cap = (order - 1) // (degree - 1)
    degrees = range(degree, cap + 1)
    for i in degrees:
        for neighbors in compositions(i, len(degrees)):
            paths = sum((j - 1) * k for j, k in zip(degrees, neighbors))
            if paths > order - 1:
                continue
            for triangles in range(i // 2 + 1):
                if i + paths - 2 * triangles <= order - 1:
                    yield i, neighbors, triangles


def solve_profiles(order, degree, edge_cap=None):
    types = list(profiles(order, degree))
    # The all-degree-d, triangle-free profile is an exact feasibility
    # certificate on the saving targets, separate from HiGHS tolerances.
    cap = (order - 1) // (degree - 1)
    regular = (degree, (degree,) + (0,) * (cap - degree), 0)
    analytic = (regular in types and 2 * comb(degree, 2) <= order - 1
                and (edge_cap is None or degree * order <= 2 * edge_cap))
    costs = [i / 2 for i, _, _ in types]
    eq = [[1] * len(types)]
    for i, j in combinations(range(degree, cap + 1), 2):
        eq.append([(k[j - degree] if v == i else -k[i - degree] if v == j else 0)
                   for v, k, _ in types])
    upper = [[comb(i, 2) for i, _, _ in types]]
    rhs = [comb(order, 2)]
    if edge_cap is not None:
        upper.append(costs)
        rhs.append(edge_cap)
    result = linprog([-e for e in costs], A_ub=upper, b_ub=rhs, A_eq=eq,
                     b_eq=[order] + [0] * (len(eq) - 1), method='highs')
    return result, analytic, len(types)


def second_moment_certificate(order, degree):
    p = Fraction(degree, order - 1)
    q = p * Fraction(degree - 1, order - 2)
    r = (degree * p - 2 * q) / (order - 3)
    assert p + (order - 2) * q == degree * p
    assert 2 * q + (order - 3) * r == degree * p
    assert max(0, 2 * p - 1) <= min(q, r) <= max(q, r) <= p
    assert (order - 2) * q <= 1
    eigenvalue = p - 2 * q + r
    assert eigenvalue >= 0
    return eigenvalue


if __name__ == '__main__':
    result, exact, count = solve_profiles(92, 9, 459)
    assert exact and result.success and abs(result.fun + 459) < 1e-7
    print(f'Order 92: {count} local types, LP feasible; edge range 414..{-result.fun:g}')
    print('Exact regular certificate: 10 radius-two slots and 19 two-step endpoints unused per vertex')
    eigenvalue = second_moment_certificate(92, 9)
    print(f'Order 92: two-edge moment SDP feasible, covariance eigenvalue {eigenvalue} on the degree-null space')
    result, exact, _ = solve_profiles(92, 9, 413)
    assert result.status == 2 and not exact
    print('Infeasible control: edge cap 413 contradicts the degree sum 828')
    envelope = lower_envelope(150)
    count = 0
    for n in range(1, 151):
        root = isqrt(n)
        degree = root - (root ** 2 == n)
        if envelope[n] > degree:
            continue
        order = n + degree
        result, exact, _ = solve_profiles(order, degree, 459 if order == 92 else None)
        assert result.success and exact, (n, result.message)
        second_moment_certificate(order, degree)
        count += 1
    assert count == 31
    print(f'Strict-saving targets with n <= 150 not excluded by the envelope: {count} feasible in both relaxations')
