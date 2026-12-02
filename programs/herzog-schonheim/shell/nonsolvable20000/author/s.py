"""s.py: index-level HS test for the 21 open pairs (NONSOLVABLE20000.md, Lemma F1S).

s(L) = max sum 1/d over pairwise non-coprime subsets of L.  If s(Lambda(G)) < 1, G is HS.
Two independent implementations of s:
  A: support families (a clique may be taken to be a union of full prime-support classes;
     maximise over pairwise-intersecting families of supports);
  B: Bron-Kerbosch enumeration of all maximal cliques of the non-coprimality graph.
Also checks Lambda(F x C_p) = Lambda(F) u p(Lambda(F) u {1}) against GAP (lat2.log).
Inputs: data.log (data.g), lat2.log (lat2.g).  Output: s.log.
"""
import re
from fractions import Fraction as Fr
from math import gcd
from itertools import combinations

import os
HERE = os.path.dirname(os.path.abspath(__file__)) + "/"
out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)


def read(name):
    with open(HERE + name) as f:
        return f.read().replace("\\\n", "")


def parse_data():
    txt = read("data.log")
    res = {}
    for m in re.finditer(r'id: "([^"]+)".*?Lambda: \[([^\]]*)\]', txt, re.S):
        res[m.group(1)] = sorted(int(x) for x in m.group(2).replace("\n", " ").split(",") if x.strip())
    return res


def parse_lat2():
    txt = read("lat2.log")
    res = {}
    for m in re.finditer(r"LAM\s+(\S+)\s+(\d+)\s+(\d+)\s+([\d,\s]+)", txt):
        res[m.group(1)] = (int(m.group(2)), int(m.group(3)),
                           sorted(int(x) for x in re.split(r"[,\s]+", m.group(4)) if x))
    return res


def primes_of(n):
    p, s = 2, set()
    while p * p <= n:
        while n % p == 0:
            s.add(p)
            n //= p
        p += 1
    if n > 1:
        s.add(n)
    return frozenset(s)


def s_A(L):
    """support-family implementation"""
    sup = {}
    for d in L:
        sup.setdefault(primes_of(d), []).append(d)
    types = list(sup)
    wt = [sum(Fr(1, d) for d in sup[t]) for t in types]
    m = len(types)
    best, bestfam = Fr(0), ()
    # depth-first over families of pairwise-intersecting supports
    def dfs(i, chosen, w):
        nonlocal best, bestfam
        if w > best:
            best, bestfam = w, tuple(chosen)
        for j in range(i, m):
            if all(types[j] & types[k] for k in chosen):
                chosen.append(j)
                dfs(j + 1, chosen, w + wt[j])
                chosen.pop()
    dfs(0, [], Fr(0))
    fam = sorted(sorted(types[k]) for k in bestfam)
    return best, fam


def s_B(L):
    """Bron-Kerbosch with pivot over the non-coprimality graph"""
    L = list(L)
    n = len(L)
    nb = [set(j for j in range(n) if j != i and gcd(L[i], L[j]) > 1) for i in range(n)]
    best = [Fr(0), None]
    cnt = [0]

    def bk(R, P, X):
        if not P and not X:
            cnt[0] += 1
            w = sum(Fr(1, L[i]) for i in R)
            if w > best[0]:
                best[0], best[1] = w, sorted(L[i] for i in R)
            return
        u = max(P | X, key=lambda v: len(nb[v] & P))
        for v in list(P - nb[u]):
            bk(R | {v}, P & nb[v], X & nb[v])
            P = P - {v}
            X = X | {v}
    bk(set(), set(range(n)), set())
    return best[0], best[1], cnt[0]


def both(name, L):
    a, fam = s_A(L)
    b, cl, nmax = s_B(L)
    ok = (a == b)
    say(f"  {name}: |Lambda|={len(L)} s_A={a} s_B={b} agree={ok} maxcliques={nmax} "
        f"1-s={1 - a} ({float(1 - a):.4f}) HS_by_F1S={a < 1}")
    say(f"    support family: {fam}")
    say(f"    best clique min elements: {cl[:12]}{' ...' if len(cl) > 12 else ''}")
    assert ok
    return a


def main():
    data = parse_data()
    lat = parse_lat2()
    say("# s.py output")
    say("## 1. Lambda(F x C_p) formula vs GAP lattice of F x C_p")
    nbad = 0
    for key, (order, pres, L) in lat.items():
        m = re.match(r"(\d+#\d+)xC(\d+)$", key)
        if not m:
            continue
        F, p = m.group(1), int(m.group(2))
        LF = data[F]
        formula = sorted(set(LF) | {p * x for x in LF + [1]})
        eq = formula == L
        nbad += (not eq)
        say(f"  {key}: order {order}, residual {pres}, formula==GAP: {eq}")
    say(f"  mismatches: {nbad}")
    assert nbad == 0

    say("## 2. s(Lambda(G)) for the unique G of each pair with r prime or r = 1")
    res = {}
    for key, (order, pres, L) in lat.items():
        if re.match(r"(\d+#\d+)xC(\d+)$", key):
            res[key] = both(key, L)
    for F in ["14520#1", "10080#1"]:
        res[F] = both(F + " (G = F)", data[F])

    say("## 3. order 13440, core 960#i, r = 14")
    for F in ["960#1", "960#2"]:
        LG0 = lat[F + "xC7"][2]
        plus = sorted(set(LG0) | {2 * x for x in LG0})   # Lambda(G) minus {2} lies in here
        say(f" {F}: superset Lambda(G0) u 2Lambda(G0), G0 = F x C7 (index 2 excluded by Lemma I2)")
        both(F + " superset", plus)
        for key, (order, pres, L) in lat.items():
            if key.startswith(F + "_Q"):
                assert order == 13440 and pres == 960
                sub = set(L) - {2} <= set(plus)
                say(f"  {key}: Lambda(G) minus 2 inside superset: {sub}; 2 in Lambda(G): {2 in L}")
                both(key + " (with 2)", L)
                both(key + " (without 2)", [x for x in L if x != 2])
    say("## 4. Lambda(A5 x L3(2)) by Goursat (gour.log) vs lattice (data.log)")
    g = re.search(r"GOUR ([\d,]+)", read("gour.log")).group(1)
    LG = sorted(int(x) for x in g.split(","))
    say(f"  Goursat == lattice: {LG == data['10080#1']}  (|Lambda| {len(LG)} vs {len(data['10080#1'])})")
    assert LG == data["10080#1"]
    both("10080#1 (Goursat Lambda)", LG)

    say("## 5. 14520#1 bound without the order-14520 lattice (N = 11^2, Q = SL(2,5))")
    LQ = [5, 6, 10, 12, 15, 20, 24, 30, 40, 60, 120]   # indices of SL(2,5), subgroup orders 1..24
    sQ, _ = s_A(LQ)
    D = sorted({h * l for h in LQ + [1] for l in (11, 121)})
    sD = sum(Fr(1, d) for d in D)
    say(f"  s(SL(2,5)) = {sQ}; sum over D = {{h*l}} = {sD}; total = {sQ + sD} ({float(sQ + sD):.4f}) < 1: {sQ + sD < 1}")
    say(f"  Lambda(14520#1) inside Lambda(Q) u D: {set(data['14520#1']) <= set(LQ) | set(D)}")
    with open(HERE + "s.log", "w") as f:
        f.write("\n".join(out) + "\n")


main()
