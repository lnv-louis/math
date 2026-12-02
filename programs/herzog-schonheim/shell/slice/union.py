"""Truncated shell criterion (Theorem 10 in proofs2.md).

For F with classes A = {5} (or empty), B (6 | l, 5 not | l), C (10 | l or 15 | l),
and r: max over up-sets A, B <= U of Div(r), U nonempty, of
  Wu(A,B,U) / max(pi(U), pi(A)+pi(B)),
Wu = sum 1/d over {5h: h in A} u {lh: h in B, l in LB} u {lh: h in U, l in LC},
pi(D) = sum_{g in D} phi(r/g)/r.  Criterion holds iff the max is < 1.
Usage: python3 -B union.py F r [r ...]
"""
import sys
from fractions import Fraction
from math import gcd

IDX = {
    "A5": [5, 6, 10, 12, 15, 20, 30, 60],
    "SL25": [5, 6, 10, 12, 15, 20, 24, 30, 40, 60, 120],
    "A6": [6, 10, 15, 20, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360],
    "SL29": [6, 10, 15, 20, 30, 36, 40, 45, 60, 72, 80, 90, 120, 144, 180, 240, 360, 720],
    "3A6": [6, 10, 15, 18, 20, 30, 36, 40, 45, 60, 72, 90, 108, 120, 135, 180, 216, 270, 360, 540, 1080],
    "P1920": [5, 6, 10, 12, 15, 20, 24, 30, 40, 60, 80, 96, 120, 160, 192, 240, 320, 384, 480, 640, 960, 1920],
}


def classes(idx):
    A = [l for l in idx if l == 5]
    B = [l for l in idx if l % 6 == 0 and l % 5 != 0]
    C = [l for l in idx if l % 10 == 0 or l % 15 == 0]
    assert sorted(A + B + C) == sorted(idx), "index outside (*)"
    return A, B, C


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def phi(n):
    res = n
    for p in factor(n):
        res = res // p * (p - 1)
    return res


def upsets(r):
    divs = sorted((d for d in range(1, r + 1) if r % d == 0), reverse=True)
    ps = list(factor(r))
    ups = {d: [d * p for p in ps if r % (d * p) == 0] for d in divs}
    out = []

    def rec(k, cur):
        if k == len(divs):
            out.append(frozenset(cur))
            return
        d = divs[k]
        rec(k + 1, cur)
        if all(u in cur for u in ups[d]):
            cur.add(d)
            rec(k + 1, cur)
            cur.discard(d)

    rec(0, set())
    return out


def scan(F, r, verbose=True):
    LA, LB, LC = classes(IDX[F])
    L = 1
    for l in IDX[F]:
        L = L * l // gcd(L, l)
    L *= r  # every d = l*h divides r * lcm(indices)
    # scaled weights: everything times L
    U_all = upsets(r)
    pi = {D: sum(phi(r // g) for g in D) * (L // r) for D in U_all}
    best = (Fraction(-1), None)
    for U in U_all:
        if not U:
            continue
        subs = [D for D in U_all if D <= U]
        CU = {l * h for h in U for l in LC}
        Bset = {}
        for B in subs:
            Bset[B] = {l * h for h in B for l in LB}
        subsA = subs if LA else [frozenset()]
        subsB = subs if LB else [frozenset()]
        for B in subsB:
            CB = CU | Bset[B]
            for A in subsA:
                S = CB | {5 * h for h in A} if LA else CB
                assert all(L % d == 0 for d in S)
                wu = sum(L // d for d in S)
                den = max(pi[U], pi[A] + pi[B])
                q = Fraction(wu, den)
                if q > best[0]:
                    best = (q, (sorted(A), sorted(B), sorted(U)))
    if verbose:
        print(F, r, "max ratio", best[0], float(best[0]), "at A,B,U =", best[1], flush=True)
    return best


if __name__ == "__main__":
    F = sys.argv[1]
    for r in map(int, sys.argv[2:]):
        scan(F, r)
