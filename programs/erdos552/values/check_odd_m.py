"""Sanity checks for ODD_M.md (pure Python, no packages). These corroborate the proof; they are not part of it.

Part A (Step 3): for odd m <= 20001 and 3 <= d <= 300 with phi(d) >= 4, m - 2cos(2pi/d) is not a square
  in K = Q(2cos(2pi/d)). Certificate: a prime p = 1 (mod d) and a root r of P_d mod p with m - r a
  non-residue mod p. Expected: only (d, m) = (5, 1) is left uncertified (m = 1 is excluded in Step 3).
Part B (Step 3, uniform in m): in (Z/q)[x]/(P_d), q in {2, 4}, is m - x a square, for m = 1, 3 (mod 4)?
  Every d with phi(d) >= 4 and deg P_d <= 12. Expected: mod 2 exactly the d with 4 | d fail;
  mod 4 only (d, m mod 4) = (5, 1) survives.
Part C (Step 5): odd m in [3, 200000] that pass the trace and parity conditions are exactly
  {3, 11} and m = s^2 - 1 with s even.
Part D (Lemma): for q = 4, 8, 16, 32, the graph built in the Lemma (ER_q minus the absolute line, its
  pole, and q - 3 further points of a line through the pole) has q^2 - q + 2 vertices, minimum degree
  >= q - 1, and every pair of vertices has at most one common neighbour (C4-free).

Run: python3 -B check_odd_m.py   (about 7 s)
"""
import itertools
from math import gcd, isqrt


def phi(n):
    r, p, k = n, 2, n
    while p * p <= k:
        if k % p == 0:
            while k % p == 0:
                k //= p
            r -= r // p
        p += 1
    return r - r // k if k > 1 else r


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def prime_factors(n):
    out, p = set(), 2
    while p * p <= n:
        while n % p == 0:
            out.add(p)
            n //= p
        p += 1
    if n > 1:
        out.add(n)
    return out


def primitive_root(p):
    qs = prime_factors(p - 1)
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in qs))


def cyclotomic(d, cache={}):
    """Coefficients, low to high, of the d-th cyclotomic polynomial."""
    if d not in cache:
        num = [-1] + [0] * (d - 1) + [1]
        for e in range(1, d):
            if d % e == 0:
                den = cyclotomic(e)
                q = [0] * (len(num) - len(den) + 1)
                for i in range(len(q) - 1, -1, -1):
                    q[i] = num[i + len(den) - 1]
                    for j, c in enumerate(den):
                        num[i + j] -= q[i] * c
                assert not any(num[: len(den) - 1])
                num = q
        cache[d] = num
    return cache[d]


def P(d):
    """Minimal polynomial of 2cos(2pi/d), coefficients low to high (d >= 3)."""
    c = cyclotomic(d)
    h = (len(c) - 1) // 2
    D = [[2], [0, 1]]  # x^k + x^-k as a polynomial in y = x + 1/x
    for _ in range(2, h + 1):
        a, b = D[-1], D[-2]
        D.append([(a[i - 1] if i else 0) - (b[i] if i < len(b) else 0) for i in range(len(a) + 1)])
    res = [0] * (h + 1)
    res[0] = c[h]
    for k in range(1, h + 1):
        for i, v in enumerate(D[k]):
            res[i] += c[h + k] * v
    return res


def part_a(mmax=20001, dmax=300):
    unc = []
    for d in range(3, dmax + 1):
        if phi(d) < 4:
            continue
        data, p = [], d + 1
        while len(data) < 40:
            if p > 3 and is_prime(p):
                z = pow(primitive_root(p), (p - 1) // d, p)
                rs = [(pow(z, j, p) + pow(z, -j, p)) % p for j in range(1, d) if gcd(j, d) == 1]
                data.append((p, rs))
            p += d
        for m in range(1, mmax + 1, 2):
            if not any((m - r) % p and pow(m - r, (p - 1) // 2, p) == p - 1 for p, rs in data for r in rs):
                unc.append((d, m))
    print(f"A: odd m <= {mmax}, d <= {dmax}, phi(d) >= 4: uncertified {unc}")
    assert unc == [(5, 1)]


def mulmod(a, b, Pd, q):
    n = len(Pd) - 1
    r = [0] * (2 * n)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                r[i + j] += ai * bj
    for k in range(2 * n - 1, n - 1, -1):
        c = r[k] % q
        if c:
            for i in range(n + 1):
                r[k - n + i] -= c * Pd[i]
    return tuple(v % q for v in r[:n])


def part_b(dmax=200, degmax=12):
    fail2, surv4, tested = [], [], []
    for d in range(3, dmax):
        Pd = P(d)
        n = len(Pd) - 1
        if phi(d) < 4 or n > degmax:
            continue
        tested.append(d)
        sq4 = {mulmod(g, g, Pd, 4) for g in itertools.product((0, 1), repeat=n)}  # (g+2h)^2 = g^2 mod 4
        sq2 = {tuple(v % 2 for v in s) for s in sq4}
        for m in (1, 3):
            t = tuple([m, 3] + [0] * (n - 2))  # m - x mod 4
            if tuple(v % 2 for v in t) in sq2:
                if t in sq4:
                    surv4.append((d, m))
            else:
                fail2.append(d)
    four = sorted({d for d in tested if d % 4 == 0})
    print(f"B: tested d = {tested}")
    print(f"B: not a square mod 2 exactly for d = {sorted(set(fail2))}; square mod 4 only at (d, m mod 4) = {surv4}")
    assert sorted(set(fail2)) == four and surv4 == [(5, 1)]


def survives(m):
    k, g = m + 1, 0
    for mu in (2, -2, -1, 0, 1):
        t = m - mu
        if t > 0 and isqrt(t) ** 2 == t:
            s = isqrt(t)
            g = gcd(g, s if mu in (2, -2) else 2 * s)  # a - b = -k/s, and k/s even for mu in {1, 0, -1}
    return g > 0 and k % g == 0


def part_c(mmax=200000):
    got = [m for m in range(3, mmax + 1, 2) if survives(m)]
    want = sorted({3, 11} | {s * s - 1 for s in range(2, isqrt(mmax + 1) + 1, 2)})
    print(f"C: odd m in [3, {mmax}] passing trace + parity: {got[:8]} ... ({len(got)} values)")
    assert got == want


def part_d(r):
    q, irr = 1 << r, {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101}[r]

    def mul(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a >> r:
                a ^= irr
        return out

    pts = [(x, y, 1) for x in range(q) for y in range(q)] + [(x, 1, 0) for x in range(q)] + [(1, 0, 0)]
    dot = lambda u, v: mul(u[0], v[0]) ^ mul(u[1], v[1]) ^ mul(u[2], v[2])
    ell = {u for u in pts if dot(u, u) == 0}
    p = (1, 1, 1)
    assert len(ell) == q + 1 and p not in ell and all(dot(p, u) == 0 for u in ell)
    w = min(ell)  # L = w^perp passes through p because w is on ell = p^perp
    L = [u for u in pts if dot(u, w) == 0 and u != p and u not in ell]
    assert len(L) == q - 1
    V = [u for u in pts if u not in ell and u != p and u not in L[: q - 3]]
    nb = {u: [v for v in V if v != u and dot(u, v) == 0] for u in V}
    seen = set()
    for u in V:
        for a, b in itertools.combinations(nb[u], 2):
            assert (a, b) not in seen  # a second common neighbour would close a C4
            seen.add((a, b))
    dmin = min(len(x) for x in nb.values())
    assert len(V) == q * q - q + 2 and dmin >= q - 1
    print(f"D: q = {q}: {len(V)} vertices, min degree {dmin}, C4-free, so f({q*q - 2*q + 3}) >= {q*q - q + 3}")


for d in range(3, 400):  # P(d) has the right degree and vanishes at 2cos(2pi/d) to float precision
    from math import cos, pi
    assert len(P(d)) - 1 == phi(d) // 2 and abs(sum(c * (2 * cos(2 * pi / d)) ** i for i, c in enumerate(P(d)))) < 1e-6 * 4 ** len(P(d))
part_c()
part_b()
part_a()
for r in (2, 3, 4, 5):
    part_d(r)
print("all checks pass")
