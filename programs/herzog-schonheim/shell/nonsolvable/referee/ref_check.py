# Referee's own check (items 1, 3, 4, 5-T6). Exact Fractions only. Reads lat.log (own GAP run),
# census/census.yaml and split/certs.yaml as data (regex); imports nothing from the authors.
import re, sys
from fractions import Fraction as Fr
from math import gcd
from itertools import permutations, combinations
from functools import lru_cache

NMIN, NMAX = 1440, 6719
import os as _os
HERE = _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))) + "/"

def lcm(a, b): return a * b // gcd(a, b)
def primes_of(n):
    ps, p = [], 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: ps.append(n)
    return ps
def Pi(P):
    x = Fr(1)
    for p in P: x *= Fr(p, p - 1)
    return x
def rad(n):
    x = 1
    for p in primes_of(n): x *= p
    return x
def minimal(S):
    S = sorted(set(S))
    return [s for s in S if not any(t != s and s % t == 0 for t in S)]

# ---- own lattice data
LAM = {}
for line in open(HERE + "referee/lat.log"):
    if line.startswith("L "):
        m = re.match(r"L (\d+) (\d+) perfect=true size=(\d+) .*idx=\[(.*)\]", line)
        assert m, line
        LAM["%s#%s" % (m.group(1), m.group(2))] = sorted(int(x) for x in m.group(4).split(","))
ORDER = {f: int(f.split("#")[0]) for f in LAM}

# ---- ordered partitions
def set_partitions(lst):
    if not lst:
        yield []
        return
    first, rest = lst[0], lst[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p
def ordered_partitions(lst):
    for p in set_partitions(list(lst)):
        for q in permutations(p):
            yield q

def gcdl(S):
    g = 0
    for s in S: g = gcd(g, s)
    return g

@lru_cache(maxsize=None)
def GP(S):  # S: frozenset of ints (antichain); Lemma GP (a)-(d)
    if 1 in S: return Fr(1)
    prod = Fr(1)
    for s in S: prod *= 1 - Fr(1, s)
    best = 1 - prod                                       # (b)
    g = gcdl(S)
    if g != 1:
        best = min(best, Fr(1, g) * GP(frozenset(s // g for s in S)))   # (d)
    if len(S) >= 2:
        for op in ordered_partitions(sorted(S)):        # (c)
            if len(op) < 2: continue
            val, prev = Fr(0), []
            for b, B in enumerate(op):
                gb = gcdl(B)
                kap = Fr(1) if not prev else 1 - max(Fr(gb, lcm(gb, t)) for t in prev)
                val += Fr(1, gb) * GP(frozenset(s // gb for s in B)) * kap
                prev += list(B)
            best = min(best, val)
    return best

def LX(S, S0):  # Lemma X bound for class shifts S against generic shifts S0 (no other class)
    best = None
    for op in ordered_partitions(sorted(S)):
        val, prev = Fr(0), list(S0)
        for B in op:
            gb = gcdl(B)
            kap = Fr(1) if not prev else 1 - max(Fr(gb, lcm(gb, t)) for t in prev)
            val += Fr(1, gb) * GP(frozenset(s // gb for s in B)) * kap
            prev += list(B)
        best = val if best is None else min(best, val)
    return best

def S1const(F):
    return GP(frozenset(minimal(LAM[F])))

out = []
def say(*a):
    s = " ".join(str(x) for x in a)
    out.append(s); print(s)

# ---- control: known constants
say("control GP{6,10,15}=", GP(frozenset([6, 10, 15])), "(4/15); GP{8,15,28,35}=", GP(frozenset([8, 15, 28, 35])), "(61/280)")

# ---- item 1: coverage
pairs = []
for n in range(NMIN, NMAX + 1):
    for F in LAM:
        if n % ORDER[F] == 0: pairs.append((n, F))
s1 = set(p for p in pairs if S1const(p[1]) * Pi(primes_of(p[0])) <= 1)
nons1 = set(pairs) - s1
cen = {}
ctext = open(HERE + "data/census.yaml").read()
for m in re.finditer(r'\{n: (\d+), F: "([^"]+)", name: "[^"]*", r: (\d+), cPi_n: "[^"]*", rule: (\w+)', ctext):
    n = int(m.group(1))
    if NMIN <= n <= NMAX: cen[(n, m.group(2))] = m.group(4)
say("item1: perfect F with |F|<=6719:", len(LAM), " pairs:", len(pairs), " S1(own):", len(s1), " nonS1(own):", len(nons1), " census n<=6719:", len(cen))
say("item1: nonS1 not in census:", sorted(nons1 - set(cen)), " census not nonS1:", sorted(set(cen) - nons1))
from collections import Counter
say("item1: census rules n<=6719:", dict(Counter(cen.values())))

# ---- certs
cert = {}
txt = open(HERE + "data/certs.yaml").read()
for blk in txt.split('\n  - id: "')[1:]:
    fid = blk.split('"')[0]
    st = re.search(r"status: (\w+)", blk).group(1)
    cl = []
    for m in re.finditer(r'\{k: (\d+), supports: \[.*?\], members: \[(.*?)\], Sigma: \[(.*?)\], c: "(.*?)",\s*rule: "(.*?)"\}', blk, re.S):
        cl.append(dict(k=int(m.group(1)), mem=[int(x) for x in m.group(2).split(",")],
                       sig=[int(x) for x in m.group(3).split(",")], c=Fr(m.group(4)), rule=m.group(5)))
    gam = re.search(r'gamma: \{value: "(.*?)"', blk)
    lj = re.search(r'lemma_J: \{pair: \[(\d+), (\d+)\], b: (\d+), c: (\d+), t: (\d+), w_e: "(.*?)", m: (\d+), delta: "(.*?)"', blk)
    cl_line = re.search(r"\n    closes: \[(.*)\]", blk)
    closes = []
    if cl_line:
        for m in re.finditer(r"\{n: (\d+), r: (\d+), P: \[(.*?)\], PiPc: \"(.*?)\"\}", cl_line.group(1)):
            closes.append((int(m.group(1)), [int(x) for x in m.group(3).split(",")], Fr(m.group(4))))
    cert[fid] = dict(status=st, cl=cl, gamma=Fr(gam.group(1)) if gam else None, lj=lj, closes=closes)

open_pairs = sorted(p for p, r in cen.items() if r == "OPEN")
need = sorted(set(F for n, F in open_pairs))
say("item1: OPEN pairs n<=6719:", len(open_pairs), " F needed:", need)
uncl = []
for n, F in open_pairs:
    c = cert.get(F)
    if not c or c["status"] != "CERT" or n not in [x[0] for x in c["closes"]]: uncl.append((n, F))
say("item1: OPEN pairs not listed in a CERT closes:", uncl)

# ---- items 3/4: certificates
def gamma_of(cls, consts):
    # max sum over class sets with pairwise non-coprime reps (reps from actual members, reduced to radicals)
    ks = [c["k"] for c in cls if c["k"] >= 1]
    rads = {c["k"]: sorted(set(rad(x) for x in c["mem"])) for c in cls if c["k"] >= 1}
    best, bestS = Fr(0), ()
    for size in range(1, len(ks) + 1):
        for S in combinations(ks, size):
            def bt(i, chosen):
                if i == len(S): return True
                for r_ in rads[S[i]]:
                    if all(gcd(r_, q) > 1 for q in chosen):
                        if bt(i + 1, chosen + [r_]): return True
                return False
            if bt(0, []):
                v = sum(consts[k] for k in S)
                if v > best: best, bestS = v, S
    return best, bestS

bad = []
for F in need:
    c = cert[F]
    cls = sorted(c["cl"], key=lambda d: d["k"])
    lam = LAM[F]
    allm = [x for d in cls for x in d["mem"]]
    part_ok = sorted(allm) == lam and len(allm) == len(set(allm))
    sig_ok = all(sorted(d["sig"]) == minimal(d["mem"]) for d in cls)
    S0 = [d for d in cls if d["k"] == 0][0]["sig"]
    mine = {}
    notes = []
    lj = c["lj"]
    jk = set()
    delta = Fr(0)
    if lj:
        k1, k2, b, cc, t = (int(lj.group(i)) for i in range(1, 6))
        we, delta = Fr(lj.group(6)), Fr(lj.group(8))
        jk = {k1, k2}
        d1 = [d for d in cls if d["k"] == k1][0]; d2 = [d for d in cls if d["k"] == k2][0]
        we_mine = Fr(gcd(gcd(t, b), cc), t)
        dmax = (1 - we_mine) * Fr(1, lcm(b, cc))
        jok = (d1["sig"] == [b] and d2["sig"] == [cc] and t in S0 and we == we_mine and 0 <= delta <= dmax)
        mine[k1] = (1 - we_mine) * Fr(1, b) - delta
        mine[k2] = (1 - we_mine) * Fr(1, cc) - delta
        jok = jok and mine[k1] >= 0 and mine[k2] >= 0
        notes.append("J(b=%d,c=%d,t=%d,w_e=%s,delta=%s<=dmax=%s ok=%s)" % (b, cc, t, we_mine, delta, dmax, jok))
        if not jok: bad.append((F, "lemmaJ"))
    mine[0] = GP(frozenset(S0)) + delta
    for d in cls:
        if d["k"] >= 1 and d["k"] not in jk:
            mine[d["k"]] = min(LX(d["sig"], S0), GP(frozenset(d["sig"])))
    cmp_ = []
    for d in cls:
        k = d["k"]
        rel = "=" if d["c"] == mine[k] else (">" if d["c"] > mine[k] else "<BELOW")
        cmp_.append("k%d:%s%s%s" % (k, d["c"], rel, mine[k]))
        if d["c"] < mine[k]: bad.append((F, "const k%d" % k))
    consts = {d["k"]: d["c"] for d in cls}
    g, gS = gamma_of(cls, consts)
    gm, _ = gamma_of(cls, mine)
    tot = consts[0] + g
    cl_ok = []
    for n, P, PiPc in c["closes"]:
        if n > NMAX: continue
        Pm = primes_of(n)
        v = Pi(Pm) * tot
        cl_ok.append((n, str(v), Pm == P and v <= 1 and v == PiPc))
        if not (Pm == P and v <= 1): bad.append((F, "close %d" % n))
    if not part_ok: bad.append((F, "partition"))
    if not sig_ok: bad.append((F, "Sigma"))
    if g != c["gamma"]: bad.append((F, "gamma"))
    say("cert %s: partition=%s Sigma=%s %s gamma(own)=%s S=%s cert=%s gamma(own consts)=%s c0+g=%s %s closes<=6719=%s" % (
        F, part_ok, sig_ok, " ".join(cmp_), g, gS, c["gamma"], gm, tot, " ".join(notes), cl_ok))
say("items3/4 problems:", bad)

# ---- T6 pairs: (*) on own lattice, n {2,3,5}-smooth
def star(F):
    return all(l == 5 or l % 6 == 0 or l % 10 == 0 or l % 15 == 0 for l in LAM[F])
t6 = sorted(p for p, r in cen.items() if r == "T6")
badt6 = [p for p in t6 if not (star(p[1]) and set(primes_of(p[0])) <= {2, 3, 5})]
say("T6 pairs n<=6719:", len(t6), " F:", sorted(set(F for n, F in t6)), " failing (*)/smooth:", badt6)
say("(*) own lattice for all F:", {F: star(F) for F in LAM if star(F)})
open(HERE + "referee/ref_check.log", "w").write("\n".join(out) + "\n")
