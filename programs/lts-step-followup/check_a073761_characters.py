"""Compare weighted character values against the five remainder counts."""

from cmath import exp, tau


def check(p):
    h = [1]
    while (r := 10 * h[-1] % p) != 1:
        h.append(r)
    d = len(h)
    m = (p - 1) // d
    roots = [exp(1j * tau * j / m) for j in range(m)]
    for g in range(2, p):
        classes = {pow(g, d * k, p): k for k in range(m)}
        if len(classes) == m:
            break
    coset = [0] + [classes[pow(r, d, p)] for r in range(1, p)]
    counts = [0] * 10
    for r in h:
        counts[r % 10] += 1
    A, B, C, D, E = (counts[r] for r in (0, 2, 3, 4, 5))
    psi = [0, 1, 1j, -1j, -1]
    mod5, parity, signed = 0j, 0j, 0j
    for j in range(1, m):
        chi = [0] + [roots[j * k % m] for k in coset[1:]]
        value = -sum(n * chi[n % p] * psi[n % 5] for n in range(5 * p)) / (5 * p)
        induced = -sum(n * chi[n % p] * psi[n % 5]
                       for n in range(1, 10 * p, 2)) / (10 * p)
        assert abs(induced - (1 - chi[2] * psi[2]) * value) < 1e-6
        half = sum(chi[n] * psi[n % 5] for n in range(1, (p + 1) // 2))
        total = sum(chi[n] * psi[n % 5] for n in range(1, p))
        mod5 += value
        parity += induced - value / 2
        signed += 2 * chi[2] * psi[2] * half - total

    a, b, c = A + E, B + D, 2 * C
    expected_mod5 = -m * ((-6 - 2j) * a + (4 - 2j) * b + (2 + 4j) * c) / 5
    expected_parity = -m * ((-1 + 1j) * (A - E) + 1j * (B - D))
    expected_signed = m * ((E - A) + (1 + 1j) * (B - D))
    for actual, expected in [(mod5, expected_mod5), (parity, expected_parity),
                             (signed, expected_signed)]:
        assert abs(actual - expected) < 1e-6, (p, actual, expected)
    print(f"p={p} d={d} m={m}: mod5={expected_mod5}, parity={expected_parity}, "
          f"signed={expected_signed}")


if __name__ == "__main__":
    for prime in (331, 691, 2161, 24091, 311881):
        check(prime)
