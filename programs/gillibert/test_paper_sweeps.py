"""Replay the general-prime sweep lifts of the p-group paper beyond Lean's small primes.

Each check simulates block starts in the coordinates of the paper and
asserts that the starts represent every left coset exactly once.
"""
import unittest

PRIMES = [5, 7, 11, 13, 17, 19, 23]
SMALL = [5, 7, 11, 13]


def nonsquare(x, p):
    x %= p
    return x != 0 and pow(x, (p - 1) // 2, p) == p - 1


def inv(x, p):
    return pow(x % p, p - 2, p)


def f_b(x, b, p):
    return (x * x * inv(2, p) + b * x) % p


def quadratic_signs(p, b, tau):
    """Sign choice of the quadratic sweep, or None in the exceptional case."""
    signs = [1] * p
    if tau % p:
        return signs
    if b % p:
        for d in range(1, p):
            if nonsquare(b * b - d * d * inv(4, p), p):
                signs[0] = signs[d] = -1
                return signs
        raise AssertionError((p, b, tau))
    if p == 5:
        return None
    if p == 7:
        signs[0] = signs[1] = -1
        return signs
    for r in range(2, p):
        if nonsquare(-2 * inv(9, p) * (r * r - r + 1), p):
            signs[0] = signs[1] = signs[r] = -1
            return signs
    raise AssertionError((p, b, tau))


EXCEPTIONAL = [int(c) for c in "000020003310111312023021"]


def quadratic_trace(p, b, tau, signs):
    """Starts (i, L_i(m)) of p sweeps with all positive joins."""
    seen = set()
    m = (0, 0, 0)
    i = 0
    h = inv(2, p)
    for _ in range(p * p):
        seen.add((i, (m[2] - i * m[1] + (i * i * h - b * i) * m[0]) % p))
        e = signs[i]
        m = ((m[0] + e) % p, (m[1] + e * i) % p, (m[2] + e * (i * i * h + b * i)) % p)
        i += 1
        if i == p:
            i = 0
            m = (m[0], m[1], (m[2] + tau) % p)
    return seen


class QuadraticSweeps(unittest.TestCase):
    def test_strides_and_traces(self):
        for p in PRIMES:
            for b in range(p):
                for tau in range(p):
                    signs = quadratic_signs(p, b, tau)
                    if signs is None:
                        continue
                    for i in range(p):
                        s = (tau + sum(signs[j] * f_b(j - i, b, p) for j in range(p))) % p
                        self.assertNotEqual(s, 0, (p, b, tau, i))
                    if p in SMALL:
                        self.assertEqual(len(quadratic_trace(p, b, tau, signs)), p * p)

    def test_exceptional_word(self):
        p, h = 5, inv(2, 5)
        m, i, seen = [0, 0, 0], 0, set()
        for k in range(25):
            seen.add((i, (m[2] - i * m[1] + i * i * h * m[0]) % p))
            if k == 24:
                break
            code = EXCEPTIONAL[k]
            e = 1 if code in (0, 1) else -1
            eta = 1 if code in (0, 2) else -1
            m = [(m[0] + e) % p, (m[1] + e * i) % p, (m[2] + e * i * i * h) % p]
            i = (i + eta) % p
        self.assertEqual(len(seen), 25)


def two_sweep_choice(p, tau):
    r, s = p - 2, p - 1
    hh = (r + s) * inv(2, p) % p
    for sigma in (1, -1):
        for j in range(p - 2):
            t = (j - hh) % p
            u = (sigma * tau - inv(4, p) - t * t) * inv(2, p) % p
            if nonsquare(-u, p):
                return sigma, j
    return None


class LineInAbelianMaximal(unittest.TestCase):
    """Index p^3 lift for a line inside A = F_p^3, by ordinary and modified sweeps."""

    def test_two_sweeps_cover(self):
        for p in [5, 7, 11, 13, 17]:
            v = [(1, j % p, j * (j - 1) // 2 % p) for j in range(p)]
            for tau in range(p):
                choice = two_sweep_choice(p, tau)
                self.assertIsNotNone(choice, (p, tau))
                sigma, j = choice
                ordinary = [sigma] * p
                ordinary[p - 2] *= -1
                ordinary[j] *= -1
                modified = list(ordinary)
                modified[p - 2] *= -1
                modified[p - 1] *= -1
                x, seen = (0, 0, 0), set()
                for _row in range(p):
                    for col in range(p):
                        signs = modified if col == p - 1 else ordinary
                        for i in range(p):
                            seen.add((i, coset_mod_line(x, v[i], p)))
                            e = signs[i]
                            x = tuple((x[k] + e * v[i][k]) % p for k in range(3))
                        x = (x[0], x[1], (x[2] + tau) % p)
                self.assertEqual(len(seen), p ** 3, (p, tau))


def coset_mod_line(x, line, p):
    return min(tuple((x[k] + c * line[k]) % p for k in range(3)) for c in range(p))


class OutsideLineExponentPSquared(unittest.TestCase):
    """A = Z/p^2 m + F_p Nm with z = N^2 m = lam p m; conjugation by delta is T."""

    def test_rows_and_central_repeats(self):
        for p in SMALL:
            q = p * p

            def T(x):
                a, y = x
                return ((a + lam * p * y) % q, (a + y) % p)

            def Tpow(x, n):
                for _ in range(n % p):
                    x = T(x)
                return x

            for lam in range(1, p):
                for r in range(p):
                    e = 1 if (1 + r) % p else -1
                    alpha = (e + r) % p
                    x, i, seen = (0, 0), 0, set()
                    for _rep in range(p):
                        for _row in range(p):
                            for k in range(p):
                                seen.add(x)
                                if k < p - 1:
                                    d = Tpow((1, 0), i + e)
                                    x = ((x[0] + d[0]) % q, (x[1] + d[1]) % p)
                                    i = (i + alpha) % p
                                else:
                                    d = Tpow((1, 0), i - e - r)
                                    x = ((x[0] - d[0]) % q, (x[1] - d[1]) % p)
                                    i = (i - alpha) % p
                    self.assertEqual(len(seen), p ** 3, (p, lam, r))


class OutsideLineHeisenberg(unittest.TestCase):
    """Every join exponent: adjusted coordinates turn transitions into Heisenberg steps."""

    def test_coordinates_and_cover(self):
        for p in SMALL:
            h2, h12 = inv(2, p), inv(12, p)
            v = [(1, j % p, j * j * h2 % p) for j in range(p)]
            for r in range(p):
                for e in (1, -1):
                    alpha = (e + r) % p
                    if alpha == 0:
                        continue
                    ia = inv(alpha, p)
                    Fy = lambda t: (alpha * t * (t - 1) * h2 + e * t) % p
                    Fz = lambda t: (alpha * alpha * t * (t - 1) * (2 * t - 1) * h12
                                    + alpha * e * t * (t - 1) * h2 + t * h2) % p

                    def coords(x):
                        t, y, z = x
                        return (t, (y - Fy(t)) * e % p, (z - Fz(t)) * e * ia % p)

                    def step(x, eta):
                        t = x[0]
                        d = v[(alpha * t + e) % p] if eta == 1 else v[(alpha * (t - 1)) % p]
                        return tuple((x[k] + eta * d[k]) % p for k in range(3))

                    nstep = (p - 1, 1, (-1 + e * inv(2 * alpha, p)) % p)
                    for t in range(p):
                        for y in range(p):
                            for z in range(p):
                                x = (t, y, z)
                                U = coords(x)
                                self.assertEqual(coords(step(x, 1)), ((U[0] + 1) % p, U[1], U[2]))
                                self.assertEqual(coords(step(x, -1)),
                                                 ((U[0] - 1) % p, (U[1] + 1) % p,
                                                  (U[2] + nstep[2] + U[0]) % p))


if __name__ == "__main__":
    unittest.main()
