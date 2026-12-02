"""Single-class slice constants c_S(F) for mixed quotients (Corollary S2 in CORES.md), and the
perfect-group scan.  c_S(F) = Pi_S * sum_t (1/t) * GP(S-parts of the indices in slice t), where
each index l = t*s, t = non-S part, s = S-part.  fb_S = the same with dens instead of GP (full
configuration, a lower bound for the method)."""
import re
import sys
from fractions import Fraction as Fr
from itertools import combinations
from consts import GP, Pi, dens, minimal, parse, primes_of


def split(l, S):
    s = 1
    for p in S:
        while l % p == 0:
            l //= p
            s *= p
    return l, s


def cS(idx, S):
    sl = {}
    for l in idx:
        t, s = split(l, S)
        sl.setdefault(t, []).append(s)
    up = lo = Fr(0)
    for t, ss in sl.items():
        ss = minimal(ss)
        up += Fr(1, t) * GP(tuple(ss))[0]
        lo += Fr(1, t) * dens(ss)
    return Pi(S) * up, Pi(S) * lo


def table(idx, ps):
    rows = []
    for k in range(len(ps) + 1):
        for S in combinations(ps, k):
            rows.append((S,) + cS(idx, S))
    return rows


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "simple":
        for n, name, idx, mx in parse("idx.log"):
            ps = primes_of(n)
            rows = table(idx, ps)
            worst = max(rows, key=lambda r: r[1])
            print("%-10s cS_max=%s (%.4f) at S=%s; sigma(m)/m threshold %.4f" %
                  (name, worst[1], worst[1], list(worst[0]), 1 / worst[1]))
            for S, up, lo in rows:
                print("    S=%-14s c_S=%-14s (%.4f) fb=%.4f %s" % (list(S), up, up, lo, "EXACT" if up == lo else ""))
    else:  # perfect scan
        txt = open("perf.log").read()
        for m in re.finditer(r"P (\d+) (\d+) Z=(\d+) top=(\d+) max=\[([^\]]*)\]", txt):
            n, i, z, top = map(int, m.group(1, 2, 3, 4))
            mx = [int(x) for x in m.group(5).replace(" ", "").split(",") if x]
            M = minimal(mx)
            ps = primes_of(n)
            pe = GP(tuple(M))[0]
            v = pe * Pi(ps)
            kind = "simple" if z == 1 and top == n else ("cover" if top * z == n else "other")
            print("P %5d %2d Z=%-3d top=%-5d %-6s M=%-22s peel*Pi=%-12s %.4f %s" %
                  (n, i, z, top, kind, M, v, v, "OK" if v <= 1 else "FAIL"))
