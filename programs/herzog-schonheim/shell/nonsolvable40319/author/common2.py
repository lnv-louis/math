# N40319 author helpers. Exact Fractions only. Adapted from shell/nonsolvable20000/referee/common.py and
# shell/nonsolvable/author/split.py (copied, not imported).
import re, os
from fractions import Fraction as Fr
from math import gcd
from itertools import permutations, combinations
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__)) + "/"
REF = HERE + "../../nonsolvable20000/referee/"
CERTS = HERE + "../../nonsolvable/data/certs.yaml"

def lcm(a, b): return a * b // gcd(a, b)
@lru_cache(maxsize=None)
def primes_of(n):
    ps, p = [], 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: ps.append(n)
    return tuple(ps)
def supp(n): return frozenset(primes_of(n))
def Pi(P):
    x = Fr(1)
    for p in P: x *= Fr(p, p - 1)
    return x
def minimal(S):
    S = sorted(set(S))
    return tuple(s for s in S if not any(t != s and s % t == 0 for t in S))
def sigma(m): return sum(d for d in range(1, m + 1) if m % d == 0)
def divisors(r): return [d for d in range(1, r + 1) if r % d == 0]
def phi(n):
    r = n
    for p in primes_of(n): r -= r // p
    return r
def gcdl(S):
    g = 0
    for s in S: g = gcd(g, s)
    return g

# ---------------------------------------------------------------- lattices
def load_lam():
    """LAM[F] = sorted proper indices; SRC[F] = 'lattice' or 'superset(maxidx)'."""
    LAM, SRC = {}, {}
    for f in ["latA.log", "latA2.log", "latB.log", "latC.log", "latD.log", "latE.log"]:
        for line in open(REF + f):
            m = re.match(r"L (\d+) (\d+) perfect=true size=(\d+) .*ncls=(\d+) .*idx=\[(.*)\]", line)
            if m:
                k = "%s#%s" % (m.group(1), m.group(2))
                assert int(m.group(3)) == int(m.group(1))
                LAM[k] = sorted(int(x) for x in m.group(5).split(",")); SRC[k] = "lattice(referee)"
    for f in ["lat1.log", "lat2.log", "lat3.log", "lat4.log"]:
        if not os.path.exists(HERE + f): continue
        for line in open(HERE + f):
            m = re.match(r"L (\d+) (\d+) perfect=true size=(\d+) .*idx=\[(.*)\]", line)
            if m:
                k = "%s#%s" % (m.group(1), m.group(2))
                assert int(m.group(3)) == int(m.group(1))
                LAM[k] = sorted(int(x) for x in m.group(4).split(",")); SRC[k] = "lattice(author)"
    MX, ZS = {}, {}
    for line in open(HERE + "max1.log").readlines() + open(HERE + "max2.log").readlines():
        m = re.match(r"P (\d+) (\d+) perfect=true size=(\d+) .*zsize=(\d+) maxidx=\[(.*)\]", line)
        if m:
            k = "%s#%s" % (m.group(1), m.group(2))
            MX[k] = sorted(int(x) for x in m.group(5).split(",")); ZS[k] = int(m.group(4))
    for k, mx in MX.items():
        if k not in LAM:
            n = int(k.split("#")[0])
            LAM[k] = [d for d in divisors(n) if d > 1 and any(d % x == 0 for x in mx)]
            SRC[k] = "superset(maxidx)"
        else:
            assert minimal(LAM[k]) == minimal(mx), k
    return LAM, SRC, MX, ZS

# ---------------------------------------------------------------- Lemma GP (CORES.md), Lemma X, Lemma J
def ordered_partitions(items):
    items = tuple(items)
    if not items:
        yield (); return
    n = len(items)
    for mask in range(1, 1 << n):
        first = tuple(items[i] for i in range(n) if mask >> i & 1)
        rest = tuple(items[i] for i in range(n) if not mask >> i & 1)
        for tail in ordered_partitions(rest):
            yield (first,) + tail
def set_partitions(items):
    items = list(items)
    if not items:
        yield []; return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]

@lru_cache(maxsize=None)
def GP(S):
    S = minimal(S)
    if not S: return Fr(0)
    if 1 in S: return Fr(1)
    prod = Fr(1)
    for s in S: prod *= 1 - Fr(1, s)
    best = 1 - prod
    g = gcdl(S)
    if g > 1: best = min(best, Fr(1, g) * GP(tuple(s // g for s in S)))
    if len(S) >= 2:
        for op in ordered_partitions(S):
            if len(op) < 2: continue
            best = min(best, blocks(op, ()))
    return best
def blocks(op, pre):
    tot, seen = Fr(0), list(pre)
    for B in op:
        gb = gcdl(B)
        inner = GP(tuple(s // gb for s in B))
        kap = Fr(1) if not seen else 1 - max(Fr(gb, lcm(gb, t)) for t in seen)
        tot += Fr(1, gb) * inner * kap
        seen.extend(B)
    return tot
@lru_cache(maxsize=None)
def PEEL(S, S0):
    """min of GP(S) and Lemma X of S against S0."""
    S = minimal(S)
    if not S: return Fr(0)
    best = GP(S)
    if S0:
        for op in ordered_partitions(S):
            best = min(best, blocks(op, S0))
    return best

def clique_classes(sups, K):
    """all subsets S of range(K) admitting pairwise non-coprime representatives (supports)."""
    res = []
    def ok(S):
        def bt(i, chosen):
            if i == len(S): return True
            for s in sups[S[i]]:
                if all(s & t for t in chosen) and bt(i + 1, chosen + [s]): return True
            return False
        return bt(0, [])
    for r in range(1, K + 1):
        for S in combinations(range(K), r):
            if ok(S): res.append(S)
    return res

def lowerLB(Lam):
    """Lemma LB: max dens over pairwise non-coprime support families (maximal ones)."""
    sups = sorted(set(supp(x) for x in Lam), key=lambda s: (len(s), sorted(s)))
    best = [Fr(0)]
    def dens(ms):
        ms = minimal(ms)
        L = 1
        for m in ms: L = lcm(L, m)
        # inclusion-exclusion
        tot = Fr(0)
        for k in range(1, len(ms) + 1):
            for c in combinations(ms, k):
                l = 1
                for x in c: l = lcm(l, x)
                tot += Fr((-1) ** (k + 1), l)
        return tot
    def rec(i, chosen):
        if i == len(sups):
            if any(all(s & t for t in chosen) for s in sups if s not in chosen): return
            T = [x for x in Lam if supp(x) in chosen]
            if T:
                d = dens(T)
                if d > best[0]: best[0] = d
            return
        s = sups[i]
        if all(s & t for t in chosen): rec(i + 1, chosen + [s])
        rec(i + 1, chosen)
    rec(0, [])
    return best[0]

def split_search(Lam, cap_atoms=8):
    """Best c0+gamma over class splits that are unions of prime supports; Lemma X constants, plus Lemma J on
    every pair of singleton-shift classes. Returns (value, description) or (None, reason)."""
    atoms = sorted(set(supp(x) for x in Lam), key=lambda s: (len(s), sorted(s)))
    if len(atoms) > cap_atoms: return None, "atoms=%d>cap" % len(atoms)
    best = (None, None)
    for part in set_partitions(atoms):
        for zero in [None] + list(range(len(part))):
            members = [[x for x in Lam if supp(x) in set(b)] for b in part]
            S0 = minimal(members[zero]) if zero is not None else ()
            c0 = GP(S0) if S0 else Fr(0)
            cls = [j for j in range(len(part)) if j != zero]
            Sk = [minimal(members[j]) for j in cls]
            ck = [PEEL(s, S0) for s in Sk]
            sups = [sorted(set(supp(x) for x in members[j]), key=sorted) for j in cls]
            cl = clique_classes(sups, len(cls))
            g = max([sum(ck[k] for k in S) for S in cl], default=Fr(0))
            v = c0 + g
            if best[0] is None or v < best[0]:
                best = (v, dict(S0=S0, c0=c0, Sk=Sk, ck=ck, gamma=g, J=None, part=part, zero=zero))
            # Lemma J on pairs of singleton classes
            for a in range(len(cls)):
                for b in range(a + 1, len(cls)):
                    if len(Sk[a]) != 1 or len(Sk[b]) != 1: continue
                    bb, cc = Sk[a][0], Sk[b][0]
                    for t in S0:
                        we = Fr(gcd(t, gcd(bb, cc)), t)
                        dmax = (1 - we) * Fr(1, lcm(bb, cc))
                        base = list(ck)
                        base[a] = (1 - we) * Fr(1, bb); base[b] = (1 - we) * Fr(1, cc)
                        lines = [(Fr(0), Fr(1))]  # empty clique: c0+delta
                        for S in cl:
                            k = (a in S) + (b in S)
                            lines.append((sum(base[x] for x in S), Fr(1 - k)))
                        cand = {Fr(0), dmax}
                        for i in range(len(lines)):
                            for j in range(i + 1, len(lines)):
                                (b1, s1), (b2, s2) = lines[i], lines[j]
                                if s1 != s2:
                                    d = (b2 - b1) / (s1 - s2)
                                    if 0 <= d <= dmax: cand.add(d)
                        for d in cand:
                            if base[a] - d < 0 or base[b] - d < 0: continue
                            v = c0 + max(bs + sl * d for bs, sl in lines)
                            if v < best[0]:
                                best = (v, dict(S0=S0, c0=c0 + d, Sk=Sk, ck=[base[x] - d if x in (a, b) else base[x] for x in range(len(cls))],
                                                gamma=v - c0 - d, J=(bb, cc, t, d), part=part, zero=zero))
    return best

# ---------------------------------------------------------------- s(L): max weight of a pairwise non-coprime subset
def s_value(L):
    """max-weight clique over support classes (branch and bound)."""
    sup = {}
    for d in set(L):
        k = supp(d)
        sup[k] = sup.get(k, Fr(0)) + Fr(1, d)
    keys = sorted(sup, key=lambda k: -sup[k])
    n = len(keys)
    best = [Fr(0), None]
    def rec(i, chosen, w, rest):
        if w > best[0]: best[0], best[1] = w, list(chosen)
        if i == n or w + rest <= best[0]: return
        k = keys[i]
        if all(k & c for c in chosen):
            rec(i + 1, chosen + [k], w + sup[k], rest - sup[k])
        rec(i + 1, chosen, w, rest - sup[k])
    rec(0, [], Fr(0), sum(sup.values()))
    return best[0], best[1]

def s_value_elem(L):
    """independent: Bron-Kerbosch with pivot over elements (non-coprime graph)."""
    L = sorted(set(L))
    nb = {a: set(b for b in L if b != a and gcd(a, b) > 1) for a in L}
    best = [Fr(0)]
    def bk(R, P, X):
        if not P and not X:
            v = sum(Fr(1, d) for d in R)
            if v > best[0]: best[0] = v
            return
        u = max(P | X, key=lambda x: len(nb[x] & P))
        for v in list(P - nb[u]):
            bk(R | {v}, P & nb[v], X & nb[v])
            P = P - {v}; X = X | {v}
    bk(set(), set(L), set())
    return best[0]

def star(lam):
    return all(l == 5 or l % 6 == 0 or l % 10 == 0 or l % 15 == 0 for l in lam)

# ---------------------------------------------------------------- Lemma 12 constant c_S (MIXED.md)
def split_l(l, S):
    s = 1
    for p in S:
        while l % p == 0: l //= p; s *= p
    return l, s
def cS(lam, S):
    cls = {"A": [l for l in lam if l == 5], "B": [l for l in lam if l % 6 == 0 and l % 5 != 0]}
    cls["C"] = [l for l in lam if l not in cls["A"] and l not in cls["B"]]
    ts = sorted(set(split_l(l, S)[0] for l in lam))
    cU = cA = cB = Fr(0)
    for t in ts:
        sl = {X: minimal([split_l(l, S)[1] for l in cls[X] if split_l(l, S)[0] == t]) for X in "ABC"}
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

# ---------------------------------------------------------------- Theorem 10 Crit (exact), from referee t10.py
def upsets(r):
    D = sorted(divisors(r), reverse=True)
    res = []
    def rec(i, S):
        if i == len(D):
            res.append(frozenset(S)); return
        d = D[i]
        rec(i + 1, S)
        if all((m in S) for m in D[:i] if m % d == 0):
            rec(i + 1, S | {d})
    rec(0, frozenset())
    return res

def crit(lam, r, ups=None, onlyU=None):
    LA = [l for l in lam if l == 5]
    LB = [l for l in lam if l % 6 == 0 and l % 5 != 0]
    LC = [l for l in lam if l not in LA and l not in LB]
    if ups is None: ups = upsets(r)
    elems = sorted(set(l * g for l in lam for g in divisors(r)))
    idx = {e: i for i, e in enumerate(elems)}
    L = 1
    for e in elems: L = lcm(L, e)
    wt = [L // e for e in elems]
    nb = (len(elems) + 7) // 8
    tabs = []
    for c in range(nb):
        t = [0] * 256
        for byte in range(256):
            t[byte] = sum(wt[8 * c + b] for b in range(8) if byte >> b & 1 and 8 * c + b < len(elems))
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
    best, arg = Fr(0), None
    for U in ups:
        if not U: continue
        if onlyU is not None and U not in onlyU: continue
        subs = [X for X in ups if X <= U]
        subsA = subs if LA else [frozenset()]
        subsB = subs if LB else [frozenset()]
        for A in subsA:
            a = mC[U] | mA[A]
            for B in subsB:
                den = max(cnt[U], cnt[A] + cnt[B])
                w = weight(a | mB[B])
                if w * r * best.denominator > best.numerator * L * den:
                    best, arg = Fr(w * r, L * den), (sorted(U), sorted(A), sorted(B))
    return best, arg
