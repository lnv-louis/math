"""Independent recount of the j < 3000 tallies for Erdos #552(ii), R2 and R3.

Written from the criteria stated in cayley_forcing.md, vt_prime_blocks.md,
vt_nonsolvable.md and symmetric_forcing.md. It does not import or run any
lane script. Exact integer arithmetic only (Fractions where a ratio appears).

Run: python3 -B check552.py
"""
from fractions import Fraction
from math import gcd, isqrt

COUNT = 3000
A, B, C = 1555848, 1306242, 274171  # F(j) = N/2


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:  # deterministic for n < 3.3e24
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    if n % 2 == 0:
        return 2
    c = 1
    while True:
        x = y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1


def factor(n, out=None):
    out = {} if out is None else out
    for p in (2, 3, 5, 7, 11, 13):
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if is_prime(m):
            out[m] = out.get(m, 0) + 1
        else:
            d = rho(m)
            stack += [d, m // d]
    return out


def packing_violated(q, N, b):
    """True if the displayed necessary condition of symmetric_forcing.md fails:
    (q-3)^2/(b-1) - (q-3) <= N/b - 1."""
    lhs = Fraction((q - 3) ** 2, b - 1) - (q - 3)
    rhs = Fraction(N, b) - 1
    viol = lhs > rhs
    poly = q * q - q * (b * b + 6 * b - 1) + 4 * b * b + 3 * b + 2
    assert viol == (poly > 0), (q, b)  # expanded form stated in the file
    return viol


def is_pow2(x):
    return x > 0 and x & (x - 1) == 0


def centered_hex(u):  # u = d(d-1)+1  <=>  4u-3 is an odd square
    s = isqrt(4 * u - 3)
    return s * s == 4 * u - 3


def check_polynomial():
    assert gcd(gcd(A, B), C) == 1
    assert B * B - 4 * A * C == -7 * 882 ** 2
    assert factor(A) == {2: 3, 3: 4, 7: 4}
    rho_count = lambda p: sum((A * x * x + B * x + C) % p == 0 for x in range(p))
    assert rho_count(2) == rho_count(3) == rho_count(7) == 0
    # good primes: root count is 1 + (-7/p)
    for p in (5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73):
        leg = pow(-7 % p, (p - 1) // 2, p)
        chi = 1 if leg == 1 else -1
        assert rho_count(p) == 1 + chi, p
    # Bruck-Ryser residues: sums of two squares divisible by 3 (7) are divisible by 9 (49)
    for m, mm in ((3, 9), (7, 49)):
        sq = {x * x % mm for x in range(mm)}
        assert m not in {(x + y) % mm for x in sq for y in sq}


def check_profile_j50():
    q = 740 + 1764 * 50
    N = q * q + q + 2
    f = factor(N)
    p = max(f)
    m = N // p
    assert (q, p, m) == (88940, 14278723, 554)
    w = [0] + [161 if 48 <= i <= 506 else 160 for i in range(1, m)]
    assert sum(w) == q - 1
    conv = [sum(w[i] * w[(t - i) % m] for i in range(m)) for t in range(m)]
    assert conv[0] - (q - 1) <= p - 1 and max(conv[1:]) <= p
    return conv[0] - (q - 1), max(conv[1:])


def main():
    check_polynomial()
    t = dict.fromkeys(
        "linear big pack small conj conj_extra prime nonres res_cov res_left "
        "cayley solvable vt_gp vt_cl vt vt_no_gp".split(), 0)
    first_res = None
    for j in range(COUNT):
        q = 740 + 1764 * j
        N = q * q + q + 2
        assert N == 2 * (A * j * j + B * j + C)
        assert (q % 4, (q + 1) % 9, (q + 2) % 49) == (0, 3, 7)
        assert q * q <= N < (q + 1) ** 2 and isqrt(N) == q
        f = factor(N)
        prod = 1
        for pr, e in f.items():
            assert is_prime(pr)
            prod *= pr ** e
        assert prod == N and f[2] == 1
        p = max(f)
        m = N // p
        t["linear"] += p >= q - 1
        big = p > q + 3
        t["big"] += big
        pack = big and packing_violated(q, N, m)
        t["pack"] += pack
        small = (m + 3) ** 2 <= q + 10
        t["small"] += small
        if small:
            assert pack
        conj = p > 4 * q - 1 and gcd(m, p - 1) == 2
        if conj:
            assert 2 * m < q - 1
        t["conj"] += conj
        t["conj_extra"] += conj and not pack
        odd = sorted(x for x in f if x != 2)
        squarefree = all(e == 1 for e in f.values())
        ap = False
        gp = cl = False
        if squarefree and len(odd) == 1:
            t["prime"] += 1
            assert pack
            ap = True
        elif squarefree and len(odd) == 2:
            r, p2 = odd
            assert p2 == p
            if r <= 5:
                assert pack
            if (p - 1) % r:
                t["nonres"] += 1
                ap = True
            elif (2 * r + 3) ** 2 <= q + 10:
                assert pack
                t["res_cov"] += 1
                ap = True
            else:
                t["res_left"] += 1
                assert q < 9 * r * r and N % (r * r) == 2 * r
            if first_res is None and (p - 1) % r == 0:
                first_res = (j, q, r, p)
            # Gamble-Praeger route: every VT graph of order 2rp is Cayley
            gp = (r % 4 == 3 and p % 4 == 3 and (p - 1) % r != 0
                  and p != 4 * r - 1 and (r, p) not in ((7, 11), (7, 19)))
            # classification route (vt_nonsolvable.md)
            mp_exc = (p == 2 * r - 1 or 2 * p == r * r + 1 or is_pow2(p - 1)
                      or is_pow2(p + 1) or (r, p) == (7, 11))
            tri = isqrt(8 * N + 1) ** 2 == 8 * N + 1
            if tri:
                a2 = isqrt(8 * N + 1)
                assert a2 * a2 - 2 * (2 * q + 1) ** 2 == 15
            assert N > 2162  # all fixed-degree rows of the cited tables are <= 2162
            cl = ((p - 1) % r != 0 and (p + 1) % r != 0 and not mp_exc
                  and not centered_hex(r) and not centered_hex(p) and not tri)
            if cl:
                assert r > 5 or pack
        cay = pack or conj or ap
        sol = pack or ap
        vt = pack or gp or cl
        t["cayley"] += cay
        t["solvable"] += sol
        t["vt"] += vt
        t["vt_no_gp"] += pack or cl
        t["vt_gp"] += (not pack) and gp
        t["vt_cl"] += (not pack) and (not gp) and cl
        assert (not vt) or sol  # all-VT exclusions are a subset of solvable ones
    d, o = check_profile_j50()
    print(f"j=0..{COUNT-1}")
    print(f"P+(N)>=q-1: {t['linear']}   P+(N)>q+3: {t['big']}")
    print(f"exact packing: {t['pack']}   small-quotient sufficient: {t['small']}")
    print(f"Cayley conjugation: {t['conj']} ({t['conj_extra']} beyond packing)")
    print(f"prime half-order: {t['prime']}   nonresonant semiprime: {t['nonres']}")
    print(f"resonant covered by small quotient: {t['res_cov']}   residual: {t['res_left']}")
    print(f"first resonance (j,q,r,p): {first_res}")
    print(f"UNION Cayley: {t['cayley']}   solvable transitive: {t['solvable']}")
    print(f"all-VT: {t['pack']} + {t['vt_gp']} (Gamble-Praeger) + {t['vt_cl']} (tables) = {t['vt']}")
    print(f"all-VT without the Gamble-Praeger shortcut: {t['vt_no_gp']}")
    print(f"j=50 profile: diagonal after returns {d}, max off-diagonal {o}")
    assert (t["cayley"], t["solvable"], t["vt"]) == (2101, 1671, 1669)


if __name__ == "__main__":
    main()
