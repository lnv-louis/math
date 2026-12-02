"""Shell constants for simple cores F (CORES.md).  Exact rationals.

Input: idx.log (GAP: all proper subgroup indices and maximal-subgroup indices of F).
For each F:
  M      = divisibility-minimal proper indices (asserted = minimal maximal-subgroup indices,
           and every proper index is a multiple of some m in M).
  Pi     = prod_{p | |F|} p/(p-1).
  chain  = 1 - prod_{m in M} (1 - 1/m)             (product chain; ShellCore.W_iUnion_shift_add).
  peel   = best grouped-peel bound GP(M) (Lemma GP), searched over ordered set partitions.
  dens   = density of the union of mZ, m in M = W(K)/W(U) at U = N^P (full configuration);
           every valid single-class constant is >= dens.
Verdict: 'UNIFORM' iff peel * Pi <= 1 with Pi over primes(|F|) (Theorem S, single class). The theorem
needs peel * Pi <= 1 with Pi over primes(|G|): no extra prime in |G/F| when peel * Pi = 1.
"""
import re
import sys
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm


def primes_of(n):
    ps, p = [], 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ps.append(n)
    return ps


def parse(path):
    txt = open(path).read().replace("\n", " ")
    out = []
    for m in re.finditer(r'F (\d+) "([^"]+)" idx=\[([^\]]*)\]\s*max=\s*\[([^\]]*)\]', txt):
        n, name = int(m.group(1)), m.group(2)
        idx = [int(x) for x in m.group(3).replace(" ", "").split(",") if x]
        mx = [int(x) for x in m.group(4).replace(" ", "").split(",") if x]
        out.append((n, name, idx, mx))
    return out


def minimal(xs):
    xs = sorted(set(xs))
    return [x for x in xs if not any(y != x and x % y == 0 for y in xs)]


def dens(ms):
    """Density of the union of mZ, by inclusion-exclusion (exact)."""
    ms = minimal(ms)
    t = Fr(0)
    for k in range(1, len(ms) + 1):
        for S in combinations(ms, k):
            t += (-1) ** (k + 1) * Fr(1, lcm(*S))
    return t


def chain(ms):
    p = Fr(1)
    for m in ms:
        p *= 1 - Fr(1, m)
    return 1 - p


def ordered_partitions(items):
    """All ordered set partitions of a tuple into >= 1 blocks."""
    items = tuple(items)
    if not items:
        yield ()
        return
    n = len(items)
    for mask in range(1, 1 << n):
        first = tuple(items[i] for i in range(n) if mask >> i & 1)
        rest = tuple(items[i] for i in range(n) if not mask >> i & 1)
        for tail in ordered_partitions(rest):
            yield (first,) + tail


@lru_cache(maxsize=None)
def GP(shifts):
    """Grouped-peel bound: W(U(+)shifts) <= GP * W(U) for every up-set U.
    shifts = sorted tuple of positive integers (shift s <-> exponent vector v(s)); 1 = zero shift.
    Returns (bound, certificate string)."""
    shifts = tuple(sorted(set(shifts)))
    if 1 in shifts:
        return Fr(1), "0"
    best = (chain(shifts), "chain{" + ",".join(map(str, shifts)) + "}")
    g = 0
    for s in shifts:
        g = gcd(g, s)
    if g > 1:
        b, c = GP(tuple(s // g for s in shifts))
        if Fr(1, g) * b < best[0]:
            best = (Fr(1, g) * b, "%d*(%s)" % (g, c))
    if len(shifts) >= 2:
        for part in ordered_partitions(shifts):
            if len(part) < 2:
                continue
            tot, cert, seen = Fr(0), [], []
            for blk in part:
                gb = 0
                for s in blk:
                    gb = gcd(gb, s)
                inner, ic = GP(tuple(s // gb for s in blk))
                keep, cmin = Fr(1), None
                if seen:
                    cmin = min(lcm(gb, t) // gb for t in seen)
                    keep = 1 - Fr(1, cmin)
                tot += Fr(1, gb) * inner * keep
                blk_s = str(gb) if ic == "0" else "%d*%s" % (gb, ic)
                cert.append(blk_s if cmin is None else "%s(1-1/%d)" % (blk_s, cmin))
                seen.extend(blk)
                if tot >= best[0]:
                    break
            if tot < best[0]:
                best = (tot, "[" + " | ".join(cert) + "]")
    return best


def Pi(ps):
    x = Fr(1)
    for p in ps:
        x *= Fr(p, p - 1)
    return x


if __name__ == "__main__":
    rows = parse(sys.argv[1] if len(sys.argv) > 1 else "idx.log")
    for n, name, idx, mx in rows:
        M = minimal(idx)
        assert M == minimal(mx), (name, M, mx)
        assert all(any(l % m == 0 for m in M) for l in idx)
        ps = primes_of(n)
        P = Pi(ps)
        ch, (pe, cert), de = chain(M), GP(tuple(M)), dens(M)
        thr = 1 / (pe * P)
        # smallest prime q not dividing |F| that the direct form allows: Pi * q/(q-1) * peel <= 1
        q = 2
        while True:
            if n % q and all(q % p for p in range(2, q)):
                break
            q += 1
        print("%-10s n=%-6d P=%s Pi=%s M=%s" % (name, n, ps, P, M))
        print("   chain=%s (%.4f) chain*Pi=%.4f | peel=%s (%.4f) peel*Pi=%s (%.4f) | dens=%s dens*Pi=%.4f | %s"
              % (ch, ch, ch * P, pe, pe, pe * P, pe * P, de, de * P, "EXACT" if pe == de else "gap"))
        print("   cert: %s" % cert)
        print("   verdict: %s  threshold 1/(peel*Pi)=%.4f  first new prime %d: Pi*q/(q-1)*peel=%.4f"
              % ("UNIFORM" if pe * P <= 1 else "FAILS-single-class", thr, q, pe * P * Fr(q, q - 1)))
