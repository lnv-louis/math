# Round 2, Lemma U9 + fibre-type LP for Q with F-bar = A5 and Q/F-bar = C solvable.
# Part 1 (A5 computation): every deficit fibre y has T∩y = a minimal realization T0 of a bad triple S.
#   For each T0 compute
#     sstar(T0) = max sum 1/a over sets of DISTINCT A5-indices a > 1 realised by pairwise disjoint
#                 cosets inside A5 \ T0 (the distinct local indices of universal pieces in y);
#     ab(T0)    = True if T0 contains two disjoint 7-point minimal realizations of a bad triple
#                 (needed for an A-deficit and a B-deficit in the same fibre).
# Part 2: fibre-type LP. Charges (m2 from p63ss.py):
#     c(y) = m2*x - (1-m2)*dJ - dA/6 - dB/7          (x = |T∩y|, d = 0/1 deficit flags)
#     g(y) = (1 - x/60) - Pi_C * sU(y)               (Lemma U9: sum over mixed fibres of g <= 0)
#   If some mu >= 0 has c + mu*g >= 0 on every admissible mixed fibre type (> 0 when x > 0),
#   then m2|T| > (1-m2)D_J + D_A/6 + D_B/7, which gives T7 (Prop 6.3** + Lemma AS).
import itertools, sys
from fractions import Fraction as Fr
import fincrit as fc

M2 = Fr(3338963, 85050000)
if __name__ == "__main__" and "-noJ35" in sys.argv:   # J35 empty: W(V35) = 0, margin 5/112
    M2 = Fr(5, 112)
print("margin m =", M2, float(M2))
G, e = fc.build("A5"); G = sorted(G); r = len(G)
ix = {g: i for i, g in enumerate(G)}
subs = fc.all_subgroups(G, e)
cos = {}
for K in subs:
    l = r // len(K)
    if l == 1: continue
    s = cos.setdefault(l, set())
    for g in G: s.add(sum(1 << ix[fc.mul(g, h)] for h in K))
inds = sorted(cos)
L = {l: sorted(cos[l]) for l in inds}
pc = lambda m: bin(m).count("1")
BAD = {(12, 20, 30): 7, (12, 15, 20): 9, (10, 12, 15): 11, (6, 15, 20): 13, (6, 10, 15): 15}

def realizations(S, size):
    out = set()
    def rec(i, cur):
        if pc(cur) > size: return
        if i == len(S):
            if pc(cur) == size: out.add(cur)
            return
        for m in L[S[i]]: rec(i + 1, cur | m)
    rec(0, 0)
    return out

def sstar(T0):
    best = [Fr(0)]
    def rec(i, used, w):
        if w > best[0]: best[0] = w
        if i == len(inds): return
        if w + sum(Fr(1, a) for a in inds[i:]) <= best[0]: return
        a = inds[i]
        for m in L[a]:
            if not (m & used): rec(i + 1, used | m, w + Fr(1, a)); break_ok = True
        rec(i + 1, used, w)
    rec(0, T0, Fr(0))
    return best[0]

R7 = set()
for S, sz in BAD.items():
    if sz == 7: R7 |= realizations(S, 7)
types = []
for S, sz in BAD.items():
    Rs = realizations(S, sz)
    vals = {}
    for T0 in Rs:
        ss = sstar(T0)
        inside = [a for a in R7 if (a & T0) == a] if sz >= 14 else []
        both = any(not (a & b) for a in inside for b in inside)
        vals.setdefault((ss, both), 0); vals[(ss, both)] += 1
    for (ss, both), n in sorted(vals.items()):
        print(f"bad S={S} |T0|={sz}: {n} realizations with sstar={ss} ({float(ss):.4f}) A&B-possible={both}")
        types.append((S, sz, ss, both))

# s_max(x): best set-sum of distinct pairwise non-coprime A5-indices with total size <= 60 - x
SIZES = {a: 60 // a for a in inds}
cands = [s for k in range(len(inds) + 1) for s in itertools.combinations(inds, k)
         if all(fc.gcd(p, q) > 1 for p, q in itertools.combinations(s, 2))]
def smax(x):
    return max(sum((Fr(1, a) for a in s), Fr(0)) for s in cands if sum(SIZES[a] for a in s) <= 60 - x)

def lp(Pi):
    # mu interval [lo, hi]
    lo, hi = Fr(0), None
    worst_lo = worst_hi = None
    def need(c, g, tag):
        nonlocal lo, hi, worst_lo, worst_hi
        if g > 0 and c < 0:
            v = -c / g
            if v > lo: lo, worst_lo = v, tag
        elif g < 0:
            if c < 0: hi, worst_hi = Fr(-1), tag; return
            v = c / -g
            if hi is None or v < hi: hi, worst_hi = v, tag
        elif c < 0: hi, worst_hi = Fr(-1), tag
    # J-deficit fibres
    for S, sz, ss, both in types:
        for fa, fb in [(0, 0), (1, 0), (0, 1)] + ([(1, 1)] if both else []):
            c = M2 * sz - (1 - M2) - Fr(fa, 6) - Fr(fb, 7)
            g = 1 - Fr(sz, 60) - Pi * ss
            need(c, g, ("Jdef", S, ss, fa, fb))
    # other mixed fibres, x = 0..59 (x = 60: no universal piece, g = 0, c > 0)
    for x in range(0, 60):
        sm = min(Fr(60 - x, 60), smax(x))
        for fa, fb in [(0, 0), (1, 0), (0, 1), (1, 1)]:
            if 7 * (fa + fb) > x: continue
            c = M2 * x - Fr(fa, 6) - Fr(fb, 7)
            g = 1 - Fr(x, 60) - Pi * sm
            need(c, g, ("x", x, fa, fb))
    ok = hi is None or (hi >= lo and hi >= 0)
    return ok, lo, hi, worst_lo, worst_hi

for name, Pi in [("5-group", Fr(5, 4)), ("3-group", Fr(3, 2)), ("{3,5}", Fr(15, 8)), ("2-group", Fr(2))]:
    ok, lo, hi, wl, wh = lp(Pi)
    print(f"Pi_C={Pi} ({name}): {'CLOSES' if ok else 'fails'}  mu in [{float(lo):.4f}, "
          f"{'inf' if hi is None else f'{float(hi):.4f}'}]  binding lo={wl} hi={wh}")
