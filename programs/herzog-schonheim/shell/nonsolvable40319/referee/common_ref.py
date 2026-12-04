# Shared helpers for the N40319 referee scripts. Exact Fractions only.
import re, os
from fractions import Fraction as Fr
from math import gcd
from itertools import permutations
from functools import lru_cache

# copied from nonsolvable20000/referee/common.py; HERE points at that referee folder (its lattice logs)
OWN = os.path.dirname(os.path.abspath(__file__)) + "/"
HERE = OWN + "../../nonsolvable20000/referee/"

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
def rad(n):
    x = 1
    for p in primes_of(n): x *= p
    return x
def Pi(P):
    x = Fr(1)
    for p in P: x *= Fr(p, p - 1)
    return x
def minimal(S):
    S = sorted(set(S))
    return [s for s in S if not any(t != s and s % t == 0 for t in S)]
def sigma(m): return sum(d for d in range(1, m + 1) if m % d == 0)
def divisors(r): return [d for d in range(1, r + 1) if r % d == 0]
def phi(n):
    r = n
    for p in primes_of(n): r -= r // p
    return r

# ---- own lattices (GAP, this folder)
def load_lam():
    LAM, NCLS = {}, {}
    for f in ["latA.log", "latA2.log", "latB.log", "latC.log", "latD.log", "latE.log"]:
        for line in open(HERE + f):
            m = re.match(r"L (\d+) (\d+) perfect=true size=(\d+) .*ncls=(\d+) .*idx=\[(.*)\]", line)
            if m:
                k = "%s#%s" % (m.group(1), m.group(2))
                assert int(m.group(3)) == int(m.group(1))
                LAM[k] = sorted(int(x) for x in m.group(5).split(","))
    return LAM
def load_maxidx():
    MX, fail = {}, None
    for line in open(HERE + "perf0.log"):
        m = re.match(r"P (\d+) (\d+) perfect=true size=(\d+) .*maxidx=\[(.*)\]", line)
        if m: MX["%s#%s" % (m.group(1), m.group(2))] = sorted(int(x) for x in m.group(4).split(","))
        if line.startswith("FAILORDERS"): fail = line.strip()
    return MX, fail

# ---- Lemma GP (CORES.md) and Lemma X (NONSOLVABLE.md)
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
def GP(S):
    S = frozenset(S)
    if 1 in S: return Fr(1)
    prod = Fr(1)
    for s in S: prod *= 1 - Fr(1, s)
    best = 1 - prod
    g = gcdl(S)
    if g != 1:
        best = min(best, Fr(1, g) * GP(frozenset(s // g for s in S)))
    if len(S) >= 2:
        for op in ordered_partitions(sorted(S)):
            if len(op) < 2: continue
            val, prev = Fr(0), []
            for B in op:
                gb = gcdl(B)
                kap = Fr(1) if not prev else 1 - max(Fr(gb, lcm(gb, t)) for t in prev)
                val += Fr(1, gb) * GP(frozenset(s // gb for s in B)) * kap
                prev += list(B)
            best = min(best, val)
    return best

def LX(S, S0):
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

def star(lam):
    return all(l == 5 or l % 6 == 0 or l % 10 == 0 or l % 15 == 0 for l in lam)

# ---- s(L): max reciprocal sum of a pairwise non-coprime subset (brute force over support classes)
def s_value(L):
    sup = {}
    for d in L:
        k = frozenset(primes_of(d))
        sup[k] = sup.get(k, Fr(0)) + Fr(1, d)
    keys = list(sup)
    n = len(keys)
    assert n <= 22
    best, arg = Fr(0), None
    # brute force over all subsets of support classes
    for mask in range(1, 1 << n):
        ks = [keys[i] for i in range(n) if mask >> i & 1]
        ok = all(a & b for i, a in enumerate(ks) for b in ks[i + 1:])
        if ok:
            v = sum(sup[k] for k in ks)
            if v > best: best, arg = v, ks
    return best, arg

def s_value_elem(L):
    # independent: max-weight clique on elements by Bron-Kerbosch with pivot (non-coprime graph)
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
