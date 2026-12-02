import argparse
import csv
import sys
from collections import deque
from math import isqrt, sqrt

from check_values import EXACT


def prime_powers(stop):
    powers = set()
    for p in range(2, stop + 1):
        if all(p % d for d in range(2, isqrt(p) + 1)):
            q = p
            while q <= stop:
                powers.add(q)
                q *= p
    return sorted(powers)


def lower_envelope(limit):
    stop = 3 * limit + 100
    root = isqrt(stop) + 2
    while all(q * q < stop for q in prime_powers(root)):
        root *= 2
    powers = prime_powers(root)
    h = [0] + [2] * stop

    def seed(n, height):
        if 1 <= n <= stop:
            h[n] = max(h[n], height)

    for n, value in EXACT.items():
        seed(n, value - n)
    for n in range(2, 83):
        seed(n, 1 + isqrt(n - 1))
    for n in range(83, 93):
        seed(n, 10 if n == 87 else 9)

    for q in powers:
        square = q * q
        seed(square, q + 1)
        seed(square + 1, q + 1)
        seed(square - q, q)
        if q >= 3:
            seed(square - 2, q + 1)
        if q % 2 == 0 and q >= 4:
            for t in range(1, q + 2):
                if t != q:
                    seed(square - t, q + 1)
            for t in (-2, 0, 1):
                seed((q - 1) ** 2 + t, q)
        if q % 2:
            t_max = 2 * ((q + 3) // 4)
            for t in range(1, t_max + 1):
                if t != t_max - 1:
                    seed(square - t, q + 1)
            if q >= 5:
                for t in range(2, t_max + 1, 2):
                    seed(square - q - t, q)
            for t in (1, 2):
                seed(square - q + t, q)
    q_index = 0
    for n in range(1, stop + 1):
        while powers[q_index] ** 2 < n:
            q_index += 1
        seed(n, (n - 1) // (powers[q_index] - 1))

    pending = deque(range(1, stop + 1))
    used = [0] * (stop + 1)
    while pending:
        n = pending.popleft()
        height = h[n]
        if height <= used[n]:
            continue
        previous, used[n] = used[n], height
        for offset in range(max(1, previous), min(height, n)):
            if h[n - offset] < offset:
                h[n - offset] = offset
                pending.append(n - offset)
        for neighbor in (n - 1, n + 1):
            if 1 <= neighbor <= stop and h[neighbor] < height - 1:
                h[neighbor] = height - 1
                pending.append(neighbor)

    assert all(h[n] <= 2 + isqrt(n - 2) for n in range(2, stop + 1))
    assert all(h[n] <= value - n for n, value in EXACT.items() if n <= stop)
    return h[:limit + 1]


def rows(h):
    powers = prime_powers(2 * isqrt(len(h)) + 2)
    i = 0
    for n in range(1, len(h)):
        while powers[i] ** 2 < n:
            i += 1
        q = powers[i]
        p = powers[i - 1] if i else None
        refined_upper = max(4, n + 2 + isqrt(max(0, n - 2)))
        m = isqrt(max(0, n - 3))
        if m >= 8 and m % 6 == 2 and n == m * m + 3:
            refined_upper = min(refined_upper, n + m + 1)
        r = 1 + isqrt(n - 1)
        t = r * (r - 1) - n
        if r >= 5 and r % 2 and 2 <= t <= r - 3 and t % 2 == 0:
            refined_upper = min(refined_upper, n + r)
        if n == 83:
            refined_upper = 93
        if n in EXACT:
            refined_upper = EXACT[n]
        yield n, n + h[n], sqrt(n) - h[n], p, q, refined_upper


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--limit', type=int, default=10_000)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error('limit must be positive')
    writer = csv.writer(sys.stdout)
    writer.writerow(('n', 'lower', 'deficit', 'previous_prime_power', 'next_prime_power', 'selected_upper'))
    for n, lower, deficit, p, q, upper in rows(lower_envelope(args.limit)):
        writer.writerow((n, lower, f'{deficit:.9f}', p, q, upper))


if __name__ == '__main__':
    main()
