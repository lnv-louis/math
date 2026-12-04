# Independent Crit evaluation (crit3) for the T10 pairs that t10x.py left single-source.
# Plain Python sets with integer weights over a common denominator; up-sets built by closure of antichains
# (a different enumeration from common2.upsets). Usage: python3 -B t10y.py n F r [chunk k K]
import sys
from fractions import Fraction as Fr
from math import gcd
from itertools import combinations
from common2 import load_lam, HERE

def divs(r): return [d for d in range(1, r + 1) if r % d == 0]
def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)
def upsets2(r):
    D = divs(r)
    # every up-set is the up-closure of its antichain of minimal elements
    res = {frozenset()}
    def rec(start, anti):
        for i in range(start, len(D)):
            d = D[i]
            if any(d % a == 0 or a % d == 0 for a in anti): continue
            na = anti + [d]
            res.add(frozenset(g for g in D if any(g % a == 0 for a in na)))
            rec(i + 1, na)
    rec(0, [])
    return sorted(res, key=len)

n, F, r = int(sys.argv[1]), sys.argv[2], int(sys.argv[3])
chunk = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 4 else (0, 1)
LAM = load_lam()[0]
lam = LAM[F]
LA = [l for l in lam if l == 5]; LB = [l for l in lam if l % 6 == 0 and l % 5 != 0]
LC = [l for l in lam if l not in LA and l not in LB]
ups = upsets2(r)
L = 1
for l in lam:
    for g in divs(r): L = L * (l * g) // gcd(L, l * g)
cnt = {U: sum(phi(r // g) for g in U) for U in ups}
w = lambda S: sum(L // e for e in S)
best = (Fr(0), None)
nonempty = [U for U in ups if U][chunk[0]::chunk[1]]
for U in nonempty:
    subs = [X for X in ups if X <= U]
    CU = set(l * g for l in LC for g in U)
    for A in (subs if LA else [frozenset()]):
        SA = CU | set(5 * g for g in A)
        for B in (subs if LB else [frozenset()]):
            num = w(SA | set(l * g for l in LB for g in B))
            den = max(cnt[U], cnt[A] + cnt[B])
            v = Fr(num * r, L * den)
            if v > best[0]: best = (v, (sorted(U), sorted(A), sorted(B)))
s = "crit3 n=%d F=%s r=%d upsets=%d chunk=%d/%d R=%s (%.4f) arg=%s" % (n, F, r, len(ups), chunk[0], chunk[1], best[0], float(best[0]), best[1])
print(s)
open(HERE + "t10y_%d_%s_%d_%d.out" % (n, F.replace("#", "-"), chunk[0], chunk[1]), "w").write(s + "\n")
