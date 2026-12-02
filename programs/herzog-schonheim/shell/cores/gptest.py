"""Falsification test of Lemma GP: for random up-sets U = up(heads) in N^P,
W(U (+) M) <= GP(M) * W(U), exactly.  W(up X) = Pi * dens(multiples of X), computed exactly
via the divisors of lcm(X).  Also records the largest observed ratio (should approach dens(M))."""
import random
import sys
from fractions import Fraction as Fr
from math import lcm
from consts import GP, dens, minimal, parse, primes_of


def divisors_from(fac):
    ds = [1]
    for p, e in fac.items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


def factor(n, ps):
    f = {}
    for p in ps:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    assert n == 1
    return f


def phi(n, ps):
    r = n
    for p in ps:
        if n % p == 0:
            r = r // p * (p - 1)
    return r


def dmult(X, ps):
    X = minimal(X)
    L = lcm(*X)
    tot = 0
    for d in divisors_from(factor(L, ps)):
        if any(d % x == 0 for x in X):
            tot += phi(L // d, ps)
    return Fr(tot, L)


random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 274)
trials = int(sys.argv[2]) if len(sys.argv) > 2 else 300
for n, name, idx, mx in parse("idx.log"):
    ps = primes_of(n)
    M = minimal(idx)
    g = GP(tuple(M))[0]
    worst, bad = Fr(0), 0
    for t in range(trials):
        k = random.randint(1, 5)
        heads = []
        for _ in range(k):
            h = 1
            for p in ps:
                h *= p ** random.choice([0, 0, 0, 1, 1, 2, 3])
            heads.append(h)
        WU = dmult(heads, ps)
        WK = dmult([h * m for h in heads for m in M], ps)
        r = WK / WU
        worst = max(worst, r)
        if r > g:
            bad += 1
            print("FAIL", name, heads, r, g)
    print("%-10s GP=%-12s dens=%-10s max ratio=%-12s (%.5f) trials=%d fails=%d"
          % (name, g, dens(M), worst, float(worst), trials, bad))
