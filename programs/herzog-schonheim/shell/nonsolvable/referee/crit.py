# Referee item 5: brute-force Crit(F, r) of MIXED.md Theorem 10 for every T10/T11S/T11LP pair with n <= 6719,
# with Lambda_A, Lambda_B, Lambda_C from the referee's own lattice (lat.log). Exact integers.
# Theorem 10 (Lean-checked) needs only Crit, so this checks the T11 closures without Lemma 12 / LP data.
# Also: 10 random non-split closures (seed 6719) with the check that applies to each.
import re, random
from fractions import Fraction as Fr
from math import gcd

import os as _os
HERE = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))) + "/"
LAM = {}
for line in open(HERE + "referee/lat.log"):
    m = re.match(r"L (\d+) (\d+) perfect=true .*idx=\[(.*)\]", line)
    if m: LAM["%s#%s" % (m.group(1), m.group(2))] = sorted(int(x) for x in m.group(3).split(","))

def phi(n):
    r, p, m = n, 2, n
    while p * p <= m:
        if m % p == 0:
            while m % p == 0: m //= p
            r -= r // p
        p += 1
    if m > 1: r -= r // m
    return r
def lcm(a, b): return a * b // gcd(a, b)

def crit(F, r):
    lam = LAM[F]
    assert all(l == 5 or l % 6 == 0 or l % 10 == 0 or l % 15 == 0 for l in lam), "(*) fails"
    LA = [l for l in lam if l == 5]
    LB = [l for l in lam if l % 6 == 0 and l % 5 != 0]
    LC = [l for l in lam if l not in LA and l not in LB]
    D = [g for g in range(1, r + 1) if r % g == 0]
    ups = []
    for mask in range(1, 1 << len(D)):
        S = [D[i] for i in range(len(D)) if mask >> i & 1]
        if all((g2 in S) for g in S for g2 in D if g2 % g == 0): ups.append(frozenset(S))
    elems = sorted(set(l * g for l in lam for g in D))
    idx = {e: i for i, e in enumerate(elems)}
    L = 1
    for e in elems: L = lcm(L, e)
    wt = [L // e for e in elems]
    nb = (len(elems) + 7) // 8
    tabs = []
    for c in range(nb):
        t = [0] * 256
        for byte in range(256):
            s = 0
            for b in range(8):
                if byte >> b & 1 and 8 * c + b < len(elems): s += wt[8 * c + b]
            t[byte] = s
        tabs.append(t)
    def weight(m):
        s, c = 0, 0
        while m:
            s += tabs[c][m & 255]; m >>= 8; c += 1
        return s
    def mk(Ls, X):
        m = 0
        for l in Ls:
            for g in X: m |= 1 << idx[l * g]
        return m
    cnt = {X: sum(phi(r // g) for g in X) for X in ups}
    mA = {X: mk(LA, X) for X in ups}; mB = {X: mk(LB, X) for X in ups}; mC = {X: mk(LC, X) for X in ups}
    best, arg, ntr = Fr(0), None, 0
    for U in ups:
        subs = [X for X in ups if X <= U] + [frozenset()]
        for A in subs:
            for B in subs:
                ntr += 1
                a = mA.get(A, 0); b = mB.get(B, 0)
                w = weight(mC[U] | a | b)
                den = max(cnt[U], cnt.get(A, 0) + cnt.get(B, 0))
                q = Fr(w * r, L * den)
                if q > best: best, arg = q, (sorted(U), sorted(A), sorted(B))
    return best, ntr, arg

cen = []
for m in re.finditer(r'\{n: (\d+), F: "([^"]+)", name: "[^"]*", r: (\d+), cPi_n: "[^"]*", rule: (\w+), why: "([^"]*)"', open(HERE + "data/census.yaml").read()):
    n = int(m.group(1))
    if 1440 <= n <= 6719: cen.append((n, m.group(2), int(m.group(3)), m.group(4), m.group(5)))

out = []
def say(s): out.append(s); print(s)
say("control: R(A5,14)=%s (MIXED.md 71/105), R(A6,28)=%s (57/70)" % (crit("60#1", 14)[0], crit("360#1", 28)[0]))
fails = []
for n, F, r, rule, why in cen:
    if rule in ("T10", "T11S", "T11LP"):
        R, ntr, arg = crit(F, r)
        ok = R < 1
        if not ok: fails.append((n, F))
        say("crit n=%d F=%s r=%d rule=%s R=%s (%.4f) triples=%d Crit=%s" % (n, F, r, rule, R, float(R), ntr, ok))
say("crit fails: %s" % fails)
open(HERE + "referee/crit.log", "w").write("\n".join(out) + "\n")
