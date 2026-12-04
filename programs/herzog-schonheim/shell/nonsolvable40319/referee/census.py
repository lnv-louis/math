# Referee census, pairs (n, F) with NMIN <= n <= NMAX, F perfect, |F| | n. Own code; helpers copied from the
# N20000 referee (common_ref.py, cert parsing / cS / gamma from its part2.py). Author scripts not used.
# argv: NMIN NMAX tag
import re, sys, pickle
from collections import Counter
from itertools import combinations
from common_ref import *

if __name__ == "__main__":
    NMIN, NMAX, TAG = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
LAM = load_lam()                       # referee lattices, |F| <= 20000 (101 groups)
SRC = {F: "lattice(N20000 referee)" for F in LAM}
# new perfect groups 20001..40319: superset from maximal indices (perf1.log), replaced by own full lattice if present
MAXI = {}
for line in open(OWN + "perf1.log"):
    m = re.match(r"P (\d+) (\d+) perfect=true size=(\d+) .*maxidx=\[(.*)\]", line)
    if m:
        F = "%s#%s" % (m.group(1), m.group(2)); o = int(m.group(1))
        mx = sorted(int(x) for x in m.group(4).split(","))
        MAXI[F] = mx
        LAM[F] = sorted(d for d in range(2, o + 1) if o % d == 0 and any(d % x == 0 for x in mx))
        SRC[F] = "superset"
for f in ["lat_new.log", "lat_new2.log", "lat_new3.log"]:
    if os.path.exists(OWN + f):
        for line in open(OWN + f):
            m = re.match(r"L (\d+) (\d+) perfect=true size=(\d+) .*ncls=(\d+) .*idx=\[(.*)\]", line)
            if m:
                F = "%s#%s" % (m.group(1), m.group(2))
                lam = sorted(int(x) for x in m.group(5).split(","))
                assert set(lam) <= set(LAM[F]) and minimal(lam) == minimal(MAXI[F]), F
                LAM[F] = lam; SRC[F] = "lattice(own)"
ORDER = {f: int(f.split("#")[0]) for f in LAM}
out = []
def say(*a):
    s = " ".join(str(x) for x in a); out.append(s); print(s, flush=True)

# ---- Lemma 12 constant (copied from referee part2.py)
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
    return Pi(S) * (cU + max(cA, cB))

# ---- certificates (certs.yaml as data; checked against the lattice in use)
txt = open(HERE + "../../nonsolvable/data/certs.yaml").read()
cert = {}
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
    if F in CERTVAL: return CERTVAL[F]
    c = cert.get(F)
    if not c or c["status"] != "CERT" or not c["cl"]:
        CERTVAL[F] = (None, "no CERT"); return CERTVAL[F]
    cls = sorted(c["cl"], key=lambda d: d["k"])
    allm = [x for d in cls for x in d["mem"]]
    if sorted(allm) != LAM[F] or len(allm) != len(set(allm)):
        CERTVAL[F] = (None, "classes do not partition Lambda"); return CERTVAL[F]
    if not all(sorted(d["sig"]) == minimal(d["mem"]) for d in cls):
        CERTVAL[F] = (None, "Sigma not minimal"); return CERTVAL[F]
    S0 = [d for d in cls if d["k"] == 0][0]["sig"]
    own, delta, jk = {}, Fr(0), set()
    if c["lj"]:
        k1, k2, b, cc, t = (int(c["lj"].group(i)) for i in range(1, 6))
        delta = Fr(c["lj"].group(8))
        d1 = [d for d in cls if d["k"] == k1][0]; d2 = [d for d in cls if d["k"] == k2][0]
        we = Fr(gcd(gcd(t, b), cc), t)
        dmax = (1 - we) * Fr(1, lcm(b, cc))
        if not (d1["sig"] == [b] and d2["sig"] == [cc] and t in S0 and 0 <= delta <= dmax):
            CERTVAL[F] = (None, "Lemma J hypotheses"); return CERTVAL[F]
        own[k1] = (1 - we) * Fr(1, b) - delta; own[k2] = (1 - we) * Fr(1, cc) - delta
        jk = {k1, k2}
    own[0] = GP(frozenset(S0)) + delta
    for d in cls:
        if d["k"] >= 1 and d["k"] not in jk:
            own[d["k"]] = min(LX(d["sig"], S0), GP(frozenset(d["sig"])))
    CERTVAL[F] = (own[0] + gamma_of(cls, own), "ok")
    return CERTVAL[F]

# ---- own class-split search (classes = unions of prime supports), Lemma GP / X, optional one Lemma J pair
def set_parts(lst):
    if not lst:
        yield []; return
    f, rest = lst[0], lst[1:]
    for p in set_parts(rest):
        for i in range(len(p)): yield p[:i] + [[f] + p[i]] + p[i + 1:]
        yield [[f]] + p

SPLITVAL = {}
def split_search(F):
    if F in SPLITVAL: return SPLITVAL[F]
    lam = LAM[F]
    sup = {}
    for l in lam: sup.setdefault(frozenset(primes_of(l)), []).append(l)
    keys = sorted(sup, key=lambda k: (len(k), sorted(k)))
    best = (None, None)
    if len(keys) > 8:
        SPLITVAL[F] = best; return best
    for part in set_parts(keys):
        for i0 in range(-1, len(part)):        # -1: empty class 0
            blocks = [part[i0]] if i0 >= 0 else [[]]
            blocks += [b for j, b in enumerate(part) if j != i0]
            cls = []
            for k, b in enumerate(blocks):
                mem = sorted(x for key in b for x in sup[key])
                cls.append(dict(k=k, mem=mem, sig=minimal(mem)))
            S0 = cls[0]["sig"]
            base = {0: GP(frozenset(S0)) if S0 else Fr(0)}
            for d in cls[1:]:
                base[d["k"]] = min(LX(d["sig"], S0), GP(frozenset(d["sig"])))
            cand = [(base[0] + gamma_of(cls[1:], base), "X")]
            # one Lemma J pair: classes with one shift each, t in S0
            one = [d for d in cls[1:] if len(d["sig"]) == 1]
            for d1, d2 in combinations(one, 2):
                b, cc = d1["sig"][0], d2["sig"][0]
                for t in S0:
                    we = Fr(gcd(gcd(t, b), cc), t)
                    dmax = (1 - we) * Fr(1, lcm(b, cc))
                    def val(delta):
                        cst = dict(base); cst[0] = base[0] + delta
                        cst[d1["k"]] = (1 - we) * Fr(1, b) - delta; cst[d2["k"]] = (1 - we) * Fr(1, cc) - delta
                        if cst[d1["k"]] < 0 or cst[d2["k"]] < 0: return None
                        return cst[0] + gamma_of(cls[1:], cst)
                    for delta in (Fr(0), dmax, dmax / 2):
                        v = val(delta)
                        if v is not None: cand.append((v, "J(%d,%d,t=%d,delta=%s)" % (b, cc, t, delta)))
            for v, how in cand:
                if best[0] is None or v < best[0]:
                    best = (v, (how, [(d["k"], d["sig"]) for d in cls]))
    SPLITVAL[F] = best
    return best

# ---- s(L): max weight pairwise non-coprime subset, via max-weight clique of intersecting supports (Bron-Kerbosch)
def s_support(L):
    sup = {}
    for d in L:
        k = frozenset(primes_of(d)); sup[k] = sup.get(k, Fr(0)) + Fr(1, d)
    keys = list(sup)
    nb = {a: set(b for b in keys if b != a and (a & b)) for a in keys}
    best = [Fr(0), None]
    def bk(R, P, X):
        if not P and not X:
            v = sum(sup[k] for k in R)
            if v > best[0]: best[0], best[1] = v, list(R)
            return
        u = max(P | X, key=lambda x: len(nb[x] & P))
        for v in list(P - nb[u]):
            bk(R | {v}, P & nb[v], X & nb[v]); P = P - {v}; X = X | {v}
    bk(set(), set(keys), set())
    return best[0]

if __name__ == "__main__":
    pairs = [(n, F) for n in range(NMIN, NMAX + 1) for F in sorted(LAM, key=lambda f: (ORDER[f], f)) if n % ORDER[F] == 0]
    rule, info = {}, {}
    for n, F in pairs:
        r = n // ORDER[F]
        P = primes_of(n)
        lam = LAM[F]
        g = GP(frozenset(minimal(lam))) * Pi(P)
        if g <= 1:
            rule[(n, F)] = "S1"; info[(n, F)] = str(g); continue
        if star(lam) and set(P) <= {2, 3, 5}:
            rule[(n, F)] = "T6"; continue
        if star(lam) and set(primes_of(ORDER[F])) <= {2, 3, 5}:
            m = r
            for p in (2, 3, 5):
                while m % p == 0: m //= p
            S = [p for p in (2, 3, 5) if (r // m) % p == 0]
            v = cS(lam, S) * Fr(sigma(m), m)
            if v < 1:
                rule[(n, F)] = "T11S"; info[(n, F)] = str(v); continue
        v, why = cert_value(F)
        if v is not None and Pi(P) * v <= 1:
            rule[(n, F)] = "SPLIT(cert)"; info[(n, F)] = str(Pi(P) * v); continue
        if v is None and F not in cert:
            v2, arg = split_search(F)
            if v2 is not None and Pi(P) * v2 <= 1:
                rule[(n, F)] = "SPLIT(own)"; info[(n, F)] = "%s %s" % (Pi(P) * v2, arg); continue
        L = sorted(set(d * l for d in divisors(r) for l in lam + [1]) - {1})
        sv = s_support(L)
        if sv < 1:
            rule[(n, F)] = "B"; info[(n, F)] = str(sv); continue
        rule[(n, F)] = "LEFT"; info[(n, F)] = "sB=%s" % sv
    say("range", NMIN, NMAX, "pairs:", len(pairs), "orders:", len(set(n for n, F in pairs)),
        "r_max:", max(n // ORDER[F] for n, F in pairs))
    say("rules:", dict(Counter(rule.values())))
    say("superset F used:", sorted(set(F for n, F in pairs if SRC[F] == "superset")))
    for p in pairs:
        out.append(" ".join(["PAIR", str(p[0]), p[1], "r=%d" % (p[0] // ORDER[p[1]]), rule[p], info.get(p, ""), "src=" + SRC[p[1]], "star=%s" % star(LAM[p[1]])]))
        if rule[p] == "LEFT": print(out[-1])
    open(OWN + "census_%s.out" % TAG, "w").write("\n".join(out) + "\n")
    pickle.dump((rule, info), open(OWN + "census_%s.pkl" % TAG, "wb"))
