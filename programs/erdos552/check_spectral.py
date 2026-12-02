from fractions import Fraction
from math import comb, gcd, isqrt


def bernstein(coeffs, left, right):
    degree = len(coeffs) - 1
    power = [sum(coeffs[i] * comb(i, j) * left ** (i - j) * (right - left) ** j
                 for i in range(j, degree + 1)) for j in range(degree + 1)]
    return [sum(power[j] * Fraction(comb(i, j), comb(degree, j))
                for j in range(i + 1)) for i in range(degree + 1)]


def nonnegative(coeffs, left, right):
    pieces = 64
    step = (right - left) / pieces
    return all(min(bernstein(coeffs, left + i * step, left + (i + 1) * step)) >= 0
               for i in range(pieces))


def check_order_46():
    p = [Fraction(c, 1_000_000) for c in (555946, 390143, -16348, -43595, 1216, 2115)]
    q = [Fraction(c, 1_000_000) for c in (459756, 395916, 11122, -45053, -812, 2200)]
    a, b = Fraction(433, 250), Fraction(3)
    assert 0 < a and a * a < 3
    assert nonnegative([p[0] - 1, *p[1:]], a, b)
    assert nonnegative(p, -b, -a)
    assert nonnegative([1 - q[0], *(-x for x in q[1:])], a, b)
    assert nonnegative([-x for x in q], -b, -a)

    order, degree, defect = 46, 7, 3
    moments = [order - 1, -degree, order * degree - degree ** 2,
               6 * order - degree ** 3,
               (order - 1) * (degree - 1) ** 2 + 2 * (degree - 1) * defect
               + order * defect - defect ** 2]
    fifth_min = -2 * (degree - 1) * order - degree * (degree - 1 - defect) ** 2
    fifth_max = fifth_min + 2 * order
    assert moments == [45, -7, 273, -67, 1785]
    assert (fifth_min, fifth_max) == (-615, -523) and p[-1] > 0 and q[-1] > 0
    lower = sum(c * m for c, m in zip(q, [*moments, fifth_min]))
    upper = sum(c * m for c, m in zip(p, [*moments, fifth_max]))
    assert 21 < lower <= upper < 22
    print(f'Order 46: exact Bernstein bounds give {lower} <= N_+ <= {upper}; no integer')


def cycle_norms(x, order):
    previous, current = 2, x
    norms = {}
    for d in range(2, order + 1):
        previous, current = current, x * current - previous
        if d == 2:
            continue
        divisor = (x - 2) * (x + 2 if d % 2 == 0 else 1)
        for e, value in norms.items():
            if d % e == 0:
                divisor *= value ** 2
        square, remainder = divmod(current - 2, divisor)
        root = isqrt(square)
        assert remainder == 0 and root ** 2 == square
        norms[d] = root
    return norms


def cycle_trace_obstruction(degree, norms):
    x = degree - 1
    if any(isqrt(value) ** 2 == value for d, value in norms.items() if d not in (3, 4, 6)):
        return False
    divisor = gcd(*(isqrt(x - mu) for mu in range(-2, 3)
                    if isqrt(x - mu) ** 2 == x - mu))
    return degree % divisor != 0 if divisor else degree != 0


def check_cycle_norms(degree, order):
    x = degree - 1
    assert order == degree * (degree - 1) + 3 and (degree + 1) * (degree - 1) > order - 1
    assert [isqrt(x - mu) for mu in range(-2, 3) if isqrt(x - mu) ** 2 == x - mu] == [3]
    assert cycle_trace_obstruction(degree, cycle_norms(x, order))
    print(f'Order {order}: no square field norm at irrational cycle orders 3..{order}; rational trace impossible')


if __name__ == '__main__':
    check_order_46()
    check_cycle_norms(8, 59)
    check_cycle_norms(10, 93)
