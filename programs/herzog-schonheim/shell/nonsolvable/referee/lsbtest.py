# Referee item 6: falsification of the LSB (Theorem S form) at the certificate constants, and of Lemma J itself.
# Exact weights by a method different from the authors' closed form: for heads H (integers),
# W(up H) = Pi_P * dens(U_h hZ), and dens = sum_{d | L, some h | d} phi(L/d) / L with L = lcm(H)
# (count of residues mod L with gcd = d). Pi_P cancels in every LSB, so densities are compared.
import re, random, sys
from fractions import Fraction as Fr
from math import gcd
from functools import lru_cache

import os as _os
HERE = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))) + "/"
SEED = 6719
rng = random.Random(SEED)
def lcm(a, b): return a * b // gcd(a, b)
def fac(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
@lru_cache(maxsize=None)
def divisors(L):
    ds = [1]
    for p, e in fac(L).items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return tuple(ds)
@lru_cache(maxsize=None)
def phi(n):
    r = n
    for p in fac(n): r -= r // p
    return r
def minimal(H):
    H = sorted(set(H))
    return tuple(h for h in H if not any(g != h and h % g == 0 for g in H))
@lru_cache(maxsize=None)
def dens(H):  # H tuple of heads (minimal)
    if not H: return Fr(0)
    L = 1
    for h in H: L = lcm(L, h)
    s = 0
    for d in divisors(L):
        if any(d % h == 0 for h in H): s += phi(L // d)
    return Fr(s, L)
def D(H): return dens(minimal(H))
def shift(H, S): return [h * s for h in H for s in S]

# ---- certificate shapes, read as data from certs.yaml
txt = open(HERE + "data/certs.yaml").read()
def load(fid):
    blk = txt.split('\n  - id: "%s"' % fid)[1].split('\n  - id: "')[0]
    cl = {}
    for m in re.finditer(r'\{k: (\d+), supports: \[.*?\], members: \[(.*?)\], Sigma: \[(.*?)\], c: "(.*?)"', blk, re.S):
        cl[int(m.group(1))] = ([int(x) for x in m.group(3).split(",")], Fr(m.group(4)))
    return cl
SHAPES = {"168#1": [2, 3, 5, 7], "336#1": [2, 3, 5, 7],"960#1": [2, 3, 5], "5760#1": [2, 3, 5], "3600#1": [2, 3, 5], "3000#1": [2, 3, 5], "4860#1": [2, 3, 5]}

def rand_head(P, emax):
    h = 1
    for p in P: h *= p ** rng.randint(0, emax)
    return h
def lsb_ratio(cl, HU, HE):
    K = shift(HU, cl[0][0])
    rhs = cl[0][1] * D(HU)
    for k, H in HE.items():
        K += shift(H, cl[k][0]); rhs += cl[k][1] * D(H)
    lhs = D(K)
    return lhs / rhs if rhs else (Fr(10 ** 9) if lhs else Fr(0))

def run_shape(cl, P, trials, emax=3):
    ks = [k for k in cl if k >= 1]
    worst, viol = Fr(0), 0
    for _ in range(trials):
        HU = [rand_head(P, emax) for _ in range(rng.randint(1, 4))]
        HE = {}
        for k in ks:
            mode = rng.random()
            if mode < 0.25: HE[k] = []
            elif mode < 0.45: HE[k] = list(HU)
            else:
                HE[k] = [rng.choice(HU) * rand_head(P, 2) for _ in range(rng.randint(1, 3))]
        q = lsb_ratio(cl, HU, HE)
        worst = max(worst, q); viol += q > 1
    # structured: principal U, E_k = U on every subset of classes
    sworst = Fr(0)
    for mask in range(1 << len(ks)):
        HE = {k: ([1] if mask >> i & 1 else []) for i, k in enumerate(ks)}
        q = lsb_ratio(cl, [1], HE); sworst = max(sworst, q); viol += q > 1
    return worst, sworst, viol

out = []
def say(s): out.append(s); print(s); sys.stdout.flush()
say("seed %d" % SEED)
say("control dens{6,10,15}=%s (4/15), dens{10,16,6}=%s (4/15)" % (D([6, 10, 15]), D([10, 16, 6])))
for fid, P in SHAPES.items():
    cl = load(fid)
    w, sw, v = run_shape(cl, P, 1500)
    say("LSB %s consts=%s: random max ratio=%s, structured max=%s, violations=%d" % (fid, {k: str(c) for k, (s, c) in cl.items()}, w, sw, v))

# ---- negative controls
cl = load("960#1")
nc1 = dict(cl); d = Fr(1, 60)
nc1[0] = (cl[0][0], cl[0][1] + d); nc1[1] = (cl[1][0], cl[1][1] - d); nc1[3] = (cl[3][0], cl[3][1] - d)  # delta = 2*delta_max
w, sw, v = run_shape(nc1, [2, 3, 5], 400)
say("NEG1 960#1 with delta=2*delta_max: random max=%s structured max=%s violations=%d (must be >0)" % (w, sw, v))
nc2 = {0: ([10], Fr(1, 10)), 1: ([16], Fr(1, 24)), 2: ([5], Fr(1, 10)), 3: ([6], Fr(2, 15)), 4: ([15], Fr(1, 30))}  # 16 peeled vs class-6 shift
w, sw, v = run_shape(nc2, [2, 3, 5], 400)
say("NEG2 960#1 with 16 discounted against class {6} (c16=1/24, no J): random max=%s structured max=%s violations=%d (must be >0)" % (w, sw, v))
nc3 = {k: (s, c * Fr(19, 20)) for k, (s, c) in load("168#1").items()}
w, sw, v = run_shape(nc3, [2, 3, 5, 7], 400)
say("NEG3 168#1 constants x19/20: random max=%s structured max=%s violations=%d (must be >0)" % (w, sw, v))

# ---- Lemma J exhaustive box: all antichains U, A, B in a box with up(A), up(B) inside up(U)
def antichains(box):
    els = sorted(box)
    res = []
    def rec(i, cur):
        if i == len(els):
            res.append(tuple(cur)); return
        rec(i + 1, cur)
        x = els[i]
        if all(x % y != 0 and y % x != 0 for y in cur): rec(i + 1, cur + [x])
    rec(0, [])
    return res
def inU(H, HU): return all(any(h % u == 0 for u in HU) for h in H)
def lemmaJ_box(S0, b, c, t, delta, box, label):
    we = Fr(gcd(gcd(t, b), c), t)
    from itertools import product
    gp0 = D(S0) if len(S0) == 1 else None
    assert gp0 is not None
    ACs = antichains(box)
    worst, viol, n = Fr(0), 0, 0
    for HU in ACs:
        if not HU: continue
        subs = [H for H in ACs if inU(H, HU)]
        dU = D(HU)
        X = shift(HU, S0)
        for HA in subs:
            for HB in subs:
                lhs = D(X + shift(HA, [b]) + shift(HB, [c]))
                rhs = (gp0 + delta) * dU + ((1 - we) * Fr(1, b) - delta) * D(HA) + ((1 - we) * Fr(1, c) - delta) * D(HB)
                q = lhs / rhs; n += 1
                worst = max(worst, q); viol += q > 1
    say("LemmaJ box %s: S0=%s b=%d c=%d t=%d delta=%s antichains=%d triples=%d max ratio=%s violations=%d" % (label, S0, b, c, t, delta, len(ACs), n, worst, viol))
    return viol
box235 = [2 ** a * 3 ** e * 5 ** f for a in range(3) for e in range(2) for f in range(2)]
lemmaJ_box([10], 16, 6, 10, Fr(1, 60), box235, "A5 shape")
lemmaJ_box([6], 16, 10, 6, Fr(1, 120), box235, "A6 shape")
lemmaJ_box([10], 16, 6, 10, Fr(2, 60), box235, "NEG delta=2*dmax")
# random generic (b, c, t) at delta_max on a smaller box
boxB = [2 ** a * 3 ** e * 5 ** f for a in range(2) for e in range(2) for f in range(2)]
gv = 0
for _ in range(12):
    t = rand_head([2, 3, 5], 2); b = rand_head([2, 3, 5], 3); c = rand_head([2, 3, 5], 3)
    if t == 1 or b == 1 or c == 1: continue
    we = Fr(gcd(gcd(t, b), c), t)
    dm = (1 - we) * Fr(1, lcm(b, c))
    gv += lemmaJ_box([t], b, c, t, dm, boxB, "generic")
say("LemmaJ generic violations total=%d" % gv)
open(HERE + "referee/lsbtest.log", "w").write("\n".join(out) + "\n")
