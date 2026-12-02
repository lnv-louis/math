import argparse
from math import isqrt
from pathlib import Path


def is_prime_power(q):
    if q < 2:
        return False
    p = next((p for p in range(2, isqrt(q) + 1) if q % p == 0), q)
    while q % p == 0:
        q //= p
    return q == 1


def families(q):
    # Each triple is (witness order, minimum-degree lower bound, source).
    yield q*q + q, q, "Parsons"
    yield q*q + q + 1, q, "Parsons"
    yield q*q - 1, q - 1, "Zhang–Chen–Cheng Gamma"
    if q % 2 == 0:
        for t in [*range(1, q), q + 1]:
            yield q*q + q - t, q, "Parsons"
        yield q*q + 1, q, "characteristic-two deletion"
        if q >= 4:
            for t in (-2, 0, 1):
                yield q*q - q + t, q - 1, "Zhang–Chen–Cheng even"
    else:
        limit = 2 * ((q + 3) // 4)
        for t in range(1, limit + 1):
            if t != limit - 1:
                yield q*q + q - t, q, "Zhang–Chen–Cheng odd polarity"
        for s in range(q*q - q + 1, q*q):
            yield s + q - 1, q - 1, "Monte Carmelo"
        if q >= 5:
            for t in range(2, limit + 1, 2):
                yield q*q - t - 1, q - 1, "Zhang–Chen–Cheng odd Gamma"


def lower_bound(n):
    baseline = (2, "cycle") if n == 3 or n >= 5 else (int(n >= 2), "star or singleton")
    candidates = [(baseline[0], 0, n, baseline[1])]
    for q in range(2, isqrt(n) + 3):
        if is_prime_power(q):
            candidates.extend((degree - (order - n), q, order, source)
                              for order, degree, source in families(q) if order >= n)
    return max(candidates)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Screen graph orders against polarity constructions.")
    parser.add_argument("orders", type=int, nargs="+")
    orders = parser.parse_args().orders
    if min(orders) < 1:
        parser.error("orders must be positive")
    certified = {}
    for row in Path(__file__).with_name("late_windows.tsv").read_bytes().splitlines()[1:]:
        n, _, degree, *_ = row.split()
        certified[int(n)] = int(degree)
    for n in orders:
        degree, q, order, source = lower_bound(n)
        print(f"N={n}: mu >= {degree}; deficit <= {isqrt(n) - degree} "
              f"({source}{f', q={q}, witness order {order}' if q else ''}).")
        if n in certified:
            print(f"  Exact by late-window certificates: mu = {certified[n]}.")
