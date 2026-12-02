# Part 2: every (n, F), 6720 <= n <= 20000, F perfect with |F| | n. Own lattices; census/certs read as data only.
import re, sys
from collections import Counter
from itertools import combinations
from common import *

NMIN, NMAX = 6720, 20000
LAM = load_lam()
MX, FAILLINE = load_maxidx()
ORDER = {f: int(f.split("#")[0]) for f in LAM}
out = []
def say(*a):
    s = " ".join(str(x) for x in a); out.append(s); print(s)

say("library:", FAILLINE, " perfect groups <=20000 (maxsub run):", len(MX), " full lattices:", len(LAM))
assert set(MX) == set(LAM)
# minimal elements of Lambda must equal minimal maximal indices
bad_min = [F for F in LAM if minimal(LAM[F]) != minimal(MX[F])]
say("minimal(Lambda) == minimal(max indices) fails:", bad_min)

# ---- Lemma 12 constant c_S (MIXED.md), own implementation
def split(l, S):
    s = 1
    for p in S:
        while l % p == 0: l //= p; s *= p
    return l, s
def cS(lam, S):
    cls = {"A": [l for l in lam if l == 5], "B": [l for l in lam if l % 6 == 0 and l % 5 != 0]}
    cls["C"] = [l for l in lam if l not in cls["A"] and l not in cls["B"]]
    ts = sorted(set(split(l, S)[0] for l in lam))
    cU = cA = cB = Fr(0)
    for t in ts:
        sl = {X: minimal([split(l, S)[1] for l in cls[X] if split(l, S)[0] == t]) for X in "ABC"}
        prod = Fr(1)
        for s in sl["C"]: prod *= 1 - Fr(1, s)
        cU += Fr(1, t) * (1 - prod)
        for X in "AB":
            v = Fr(0)
            for s in sl[X]:
                we = max([Fr(s, lcm(s, u)) for u in sl["C"]], default=Fr(0))
                v += Fr(1, s) * (1 - we)
            if X == "A": cA += Fr(1, t) * v
            else: cB += Fr(1, t) * v
    PiS = Pi(S)
    return PiS * (cU + max(cA, cB))

# ---- certificates (certs.yaml as data)
CERTS = HERE + "../../nonsolvable/data/certs.yaml"
cert = {}
txt = open(CERTS).read()
for blk in txt.split('\n  - id: "')[1:]:
    fid = blk.split('"')[0]
    st = re.search(r"status: (\w+)", blk).group(1)
    cl = []
    for m in re.finditer(r'\{k: (\d+), supports: \[.*?\], members: \[(.*?)\], Sigma: \[(.*?)\], c: "(.*?)",\s*rule: "(.*?)"\}', blk, re.S):
        cl.append(dict(k=int(m.group(1)), mem=[int(x) for x in m.group(2).split(",")],
                       sig=[int(x) for x in m.group(3).split(",")], c=Fr(m.group(4))))
    lj = re.search(r'lemma_J: \{pair: \[(\d+), (\d+)\], b: (\d+), c: (\d+), t: (\d+), w_e: "(.*?)", m: (\d+), delta: "(.*?)"', blk)
    cert[fid] = dict(status=st, cl=cl, lj=lj)

def gamma_of(cls, consts):
    ks = [c["k"] for c in cls if c["k"] >= 1]
    mem = {c["k"]: sorted(set(c["mem"])) for c in cls if c["k"] >= 1}
    best = Fr(0)
    for size in range(1, len(ks) + 1):
        for S in combinations(ks, size):
            def bt(i, chosen):
                if i == len(S): return True
                for x in mem[S[i]]:
                    if all(gcd(x, q) > 1 for q in chosen) and bt(i + 1, chosen + [x]): return True
                return False
            if bt(0, []):
                best = max(best, sum(consts[k] for k in S))
    return best

CERTVAL = {}
def cert_value(F):
    """Return (c0+gamma) recomputed with own bounds, or (None, reason). Uses certificate constants only if >= own bound."""
    if F in CERTVAL: return CERTVAL[F]
    c = cert.get(F)
    if not c or c["status"] != "CERT" or not c["cl"]:
        CERTVAL[F] = (None, "no CERT"); return CERTVAL[F]
    cls = sorted(c["cl"], key=lambda d: d["k"])
    allm = [x for d in cls for x in d["mem"]]
    if sorted(allm) != LAM[F] or len(allm) != len(set(allm)):
        CERTVAL[F] = (None, "classes do not partition own Lambda"); return CERTVAL[F]
    if not all(sorted(d["sig"]) == minimal(d["mem"]) for d in cls):
        CERTVAL[F] = (None, "Sigma not minimal"); return CERTVAL[F]
    S0 = [d for d in cls if d["k"] == 0][0]["sig"]
    own = {}
    delta, jk = Fr(0), set()
    if c["lj"]:
        k1, k2, b, cc, t = (int(c["lj"].group(i)) for i in range(1, 6))
        delta = Fr(c["lj"].group(8))
        d1 = [d for d in cls if d["k"] == k1][0]; d2 = [d for d in cls if d["k"] == k2][0]
        we = Fr(gcd(gcd(t, b), cc), t)
        dmax = (1 - we) * Fr(1, lcm(b, cc))
        if not (d1["sig"] == [b] and d2["sig"] == [cc] and t in S0 and 0 <= delta <= dmax):
            CERTVAL[F] = (None, "Lemma J hypotheses"); return CERTVAL[F]
        own[k1] = (1 - we) * Fr(1, b) - delta
        own[k2] = (1 - we) * Fr(1, cc) - delta
        if own[k1] < 0 or own[k2] < 0:
            CERTVAL[F] = (None, "Lemma J negative"); return CERTVAL[F]
        jk = {k1, k2}
    own[0] = GP(frozenset(S0)) + delta
    for d in cls:
        if d["k"] >= 1 and d["k"] not in jk:
            own[d["k"]] = min(LX(d["sig"], S0), GP(frozenset(d["sig"])))
    # use own constants (the certificate's are allowed only if >= own; report)
    below = [d["k"] for d in cls if d["c"] < own[d["k"]]]
    g = gamma_of(cls, own)
    CERTVAL[F] = (own[0] + g, "below" + str(below) if below else "ok")
    return CERTVAL[F]

# ---- Theorem B pairs (Part 1)
THMB = set([(6720, "960#1"), (6720, "960#2"), (10560, "960#1"), (10560, "960#2"), (12480, "960#1"), (12480, "960#2"),
            (16320, "960#1"), (16320, "960#2"), (18240, "960#1"), (18240, "960#2"), (13440, "960#1"), (13440, "960#2"),
            (15120, "2160#1"), (10080, "10080#1"), (14520, "14520#1")] +
           [(13440, "1920#%d" % i) for i in (1, 2, 3, 5, 6, 7)])
assert len(THMB) == 21

# ---- classify
pairs = [(n, F) for n in range(NMIN, NMAX + 1) for F in sorted(LAM, key=lambda f: (ORDER[f], f)) if n % ORDER[F] == 0]
rule = {}
rmax = 0
for n, F in pairs:
    r = n // ORDER[F]
    rmax = max(rmax, r)
    P = primes_of(n)
    lam = LAM[F]
    if GP(frozenset(minimal(lam))) * Pi(P) <= 1:
        rule[(n, F)] = "S1"; continue
    if star(lam) and set(P) <= {2, 3, 5}:
        rule[(n, F)] = "T6"; continue
    if star(lam) and set(primes_of(ORDER[F])) <= {2, 3, 5}:
        m = r
        for p in (2, 3, 5):
            while m % p == 0: m //= p
        r0 = r // m
        S = [p for p in (2, 3, 5) if r0 % p == 0]
        if cS(lam, S) * Fr(sigma(m), m) < 1:
            rule[(n, F)] = "T11S"; continue
    v, why = cert_value(F)
    if v is not None and Pi(P) * v <= 1:
        rule[(n, F)] = "CERT" + ("" if why == "ok" else "?" + why); continue
    if (n, F) in THMB:
        rule[(n, F)] = "THMB"; continue
    rule[(n, F)] = "LEFT"

say("pairs:", len(pairs), " r_max:", rmax, " orders n:", len(set(n for n, F in pairs)))
say("rules:", dict(Counter(rule.values())))
say("LEFT:", [(n, F, n // ORDER[F]) for (n, F), x in rule.items() if x == "LEFT"])
say("CERT with flags:", [(n, F, x) for (n, F), x in rule.items() if x.startswith("CERT?")])

# ---- compare with census (data)
cen = {}
for m in re.finditer(r'\{n: (\d+), F: "([^"]+)", name: "[^"]*", r: (\d+), cPi_n: "[^"]*", rule: (\w+)', open(
        HERE + "../../nonsolvable/data/census.yaml").read()):
    n = int(m.group(1))
    if NMIN <= n <= NMAX: cen[(n, m.group(2))] = m.group(4)
mine_nonS1 = set(p for p, x in rule.items() if x != "S1")
say("census entries in range:", len(cen), " census rules:", dict(Counter(cen.values())))
say("own nonS1 not in census:", sorted(mine_nonS1 - set(cen)))
say("census not own nonS1:", sorted(set(cen) - mine_nonS1))
diff = Counter((cen[p], rule[p]) for p in cen if p in rule)
say("census rule -> own rule:", dict(diff))
open(HERE + "part2.out", "w").write("\n".join(out) + "\n")
import pickle
pickle.dump(rule, open(HERE + "part2.pkl", "wb"))
