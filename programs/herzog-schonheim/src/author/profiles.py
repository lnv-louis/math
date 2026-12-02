"""Arithmetic profiles for a Herzog-Schoenheim counterexample of order n.

A profile is a set D of distinct divisors d >= 3 of n (d >= 2 if allow2) with
  sum 1/d = 1, gcd(a,b) > 1 for all a != b in D,
  every 3- and 4-subset Z-harmonic (Margolis-Schnabel Theorem B),
  no 5-subset of the form (3, 3r2, 6r3, 6r4, 6r5), r2 odd, r's pairwise coprime (MS Prop 4.7).
Usage: python3 -B profiles.py n [allow2] [maxprint]
"""
import sys
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from functools import lru_cache


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


@lru_cache(maxsize=None)
def z_harmonic(t):
    """Residues m_i mod a_i, pairwise m_i != m_j mod gcd(a_i, a_j)?"""
    t = tuple(t)
    k = len(t)
    g = [[gcd(t[i], t[j]) for j in range(k)] for i in range(k)]
    mods = []
    for i in range(k):
        m = 1
        for j in range(k):
            if j != i:
                m = m * g[i][j] // gcd(m, g[i][j])
        mods.append(m)
    # m_0 = 0 w.l.o.g.
    ranges = [range(1)] + [range(mods[i]) for i in range(1, k)]

    def rec(i, chosen):
        if i == k:
            return True
        for x in ranges[i]:
            if all((x - chosen[j]) % g[i][j] != 0 for j in range(i)):
                if rec(i + 1, chosen + [x]):
                    return True
        return False

    return rec(0, [])


def prop47(t):
    t = sorted(t)
    if t[0] != 3:
        return False
    for rest in [t[1:]]:
        for i in range(4):
            a = rest[i]
            others = [rest[j] for j in range(4) if j != i]
            if a % 3 or (a // 3) % 2 == 0:
                continue
            if any(o % 6 for o in others):
                continue
            rs = [a // 3] + [o // 6 for o in others]
            if all(gcd(x, y) == 1 for x, y in combinations(rs, 2)):
                return True
    return False


def bad_new(D, d):
    """Does adding d to D create a forbidden subset containing d?"""
    for a in D:
        if gcd(a, d) == 1:
            return True
    for s in combinations(D, 2):
        if not z_harmonic(tuple(sorted(s + (d,)))):
            return True
    for s in combinations(D, 3):
        if not z_harmonic(tuple(sorted(s + (d,)))):
            return True
    if 3 in D or d == 3:
        for s in combinations(D, 4):
            if prop47(s + (d,)):
                return True
    return False


def profiles(n, allow2=False, limit=None):
    divs = [d for d in divisors(n) if d >= (2 if allow2 else 3)]
    divs.sort()
    suffix = [Fraction(0)] * (len(divs) + 1)
    for i in range(len(divs) - 1, -1, -1):
        suffix[i] = suffix[i + 1] + Fraction(1, divs[i])
    out = []

    def rec(i, D, rem):
        if limit and len(out) >= limit:
            return
        if rem == 0:
            out.append(tuple(D))
            return
        if i >= len(divs) or suffix[i] < rem:
            return
        # smallest usable term: 1/d <= rem
        for j in range(i, len(divs)):
            d = divs[j]
            if suffix[j] < rem:
                return
            if Fraction(1, d) > rem:
                continue
            if bad_new(D, d):
                continue
            rec(j + 1, D + [d], rem - Fraction(1, d))

    rec(0, [], Fraction(1))
    return out


if __name__ == "__main__":
    n = int(sys.argv[1])
    allow2 = len(sys.argv) > 2 and sys.argv[2] == "1"
    mp = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    P = profiles(n, allow2)
    print(n, "allow2" if allow2 else "", "profiles:", len(P),
          "minlen:", min((len(p) for p in P), default=None))
    for p in P[:mp]:
        print(" ", p)
