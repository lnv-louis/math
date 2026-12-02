"""Referee implementation of FC7' and FC7'' (PRIME7.md, FC7′ and FC7″), exact Fractions.
usage: python3 -B fc.py NAME   (reads NAME.dat from export.g)
"""
import sys, time
from fractions import Fraction as Fr
from itertools import combinations
from math import gcd, lcm
from functools import lru_cache

import os
D = os.path.dirname(os.path.abspath(__file__)) + "/"
name = sys.argv[1]
t0 = time.time()
if len(sys.argv) == 2:
    sys.stdout = open(D + "fc_" + name + ".log", "w")
M = []; subs = []
with open(D + name + ".dat") as f:
    for line in f:
        p = line.split()
        if p[0] == "N": r = int(p[1])
        elif p[0] == "M": M.append(list(map(int, p[1:])))
        elif p[0] == "S":
            subs.append((int(p[1]), p[2] == "true", int(p[3]), list(map(int, p[4:]))))
assert len(M) == r
for k, isrep, idx, el in subs:
    assert len(el) * idx == r

# all left cosets, by index; class-rep subgroups by index
cosets = {}; reps = {}
for k, isrep, idx, el in subs:
    seen = 0; lst = cosets.setdefault(idx, [])
    for x in range(r):
        if seen >> x & 1: continue
        mask = 0
        for h in el: mask |= 1 << M[x][h]
        seen |= mask
        lst.append(mask)
    if isrep:
        mask = 0
        for h in el: mask |= 1 << h
        reps.setdefault(idx, []).append(mask)
for idx in cosets:
    assert len(set(cosets[idx])) == len(cosets[idx])
IDX = sorted(cosets)
print(name, "r =", r, "subgroups", len(subs), "indices", IDX, "cosets", sum(len(v) for v in cosets.values()))

# ---- mu(S): least union of one coset per index in S
mu_cache = {}
def mu(S):
    S = tuple(sorted(S))
    if S in mu_cache: return mu_cache[S]
    if not S: return 0
    if len(S) == 1: return r // S[0]
    first = min(S, key=lambda e: len(reps[e]))
    rest = [e for e in S if e != first]
    best = [sum(r // e for e in S)]
    def dfs(U, rest):
        cu = U.bit_count()
        if not rest:
            if cu < best[0]: best[0] = cu
            return
        opts = {}
        lb = cu
        for e in rest:
            d = {}
            for c in cosets[e]:
                nu = U | c
                if nu not in d: d[nu] = nu.bit_count()
            lst = sorted(d.items(), key=lambda t: t[1])
            opts[e] = lst
            lb = max(lb, lst[0][1])
        if lb >= best[0]: return
        e = max(rest, key=lambda e: opts[e][0][1])
        nrest = [x for x in rest if x != e]
        for nu, cnt in opts[e]:
            if cnt >= best[0]: break
            dfs(nu, nrest)
    for K in reps[first]:
        dfs(K, rest)
    mu_cache[S] = best[0]
    return best[0]

# ---- pack(I): max total size of pairwise disjoint cosets with distinct indices in I
@lru_cache(maxsize=None)
def clique_bound(avail):
    # max sum r/e over pairwise non-coprime subsets of avail (tuple of indices)
    best = 0
    def rec(i, chosen, s):
        nonlocal best
        if s > best: best = s
        for j in range(i, len(avail)):
            e = avail[j]
            if all(gcd(e, c) > 1 for c in chosen):
                rec(j + 1, chosen + [e], s + r // e)
    rec(0, [], 0)
    return best

pack_cache = {}
def pack(I):
    I = tuple(sorted(I))
    if I in pack_cache: return pack_cache[I]
    best = [0]
    def dfs(U, cand, used_any):
        # cand: list of (e, [cosets disjoint from U]) for remaining indices, in order
        cu = U.bit_count()
        if cu > best[0]: best[0] = cu
        if not cand: return
        avail = tuple(e for e, l in cand if l)
        ub = min(r, cu + clique_bound(avail))
        if ub <= best[0]: return
        e, lst = cand[0]
        rest = cand[1:]
        choices = lst if used_any else reps.get(e, [])
        for c in choices:
            if c & U: continue
            nU = U | c
            ncand = [(e2, [x for x in l2 if not x & c]) for e2, l2 in rest]
            dfs(nU, ncand, True)
        dfs(U, rest, used_any)
    dfs(0, [(e, list(cosets[e])) for e in I], False)
    pack_cache[I] = best[0]
    return best[0]

# ---- densities
dens_cache = {}
def dens(S):
    S = tuple(sorted(set(S)))
    if S in dens_cache: return dens_cache[S]
    T = [x for x in S if not any(y != x and x % y == 0 for y in S)]
    tot = Fr(0)
    for k in range(1, len(T) + 1):
        for c in combinations(T, k):
            tot += (-1) ** (k + 1) * Fr(1, lcm(*c))
    dens_cache[S] = tot
    return tot
Pi = Fr(35, 8)

# ---- antichains of indices (including {1})
def antichains(items):
    out = []
    def rec(i, cur):
        if cur: out.append(tuple(cur))
        for j in range(i, len(items)):
            x = items[j]
            if all(x % y and y % x for y in cur):
                rec(j + 1, cur + [x])
    rec(0, [])
    return out
if len(sys.argv) > 2 and sys.argv[2] == "pack":
    I = [int(x) for x in sys.argv[3:]]
    print("pack", I, "=", pack(I), "time %.1f s" % (time.time() - t0))
    sys.exit(0)
ACs = antichains(IDX)
print("antichains", len(ACs), "max size", max(len(h) for h in ACs))

def subsets(H):
    for k in range(len(H) + 1):
        for c in combinations(H, k):
            yield c

stats = dict(cases=0, abg=0, fc7p=0, r7=0, open=0)
fc7p_only_open = []
min_gap = None; min_case = None
min_gap_fc7p = None
open_cases = []
np_min = None
for H in ACs:
    Hs = set(H)
    lam = dens(H)
    adm = tuple(e for e in IDX if e > 1 and all(gcd(e, eta) > 1 for eta in H))
    muH = mu(H)
    pk = pack(adm)
    WT = Pi * dens([7 * e for e in H] + [8 * e for e in H])
    X = [729 * e for e in H] + [15625 * e for e in H]
    S35 = Fr(15, 4) * (dens(X + [8 * e for e in H]) - dens([8 * e for e in H]))  # (6/7)*Pi = 15/4
    for A in subsets(H):
        for B in subsets(H):
            stats["cases"] += 1
            # D = empty for 7'-heads (Lemma D0); assert 7e is never a multiple of 8e' (7-exponent)
            z7 = sum((Fr(1, 7 * e) for e in H if e not in A), Fr(0))
            Z8 = [8 * e for e in H if e not in B]
            z8 = sum((Fr(1, x) for x in Z8), Fr(0))
            z8s35 = sum((Fr(1, x) for x in Z8 if any(x % y == 0 for y in X)), Fr(0))
            UB78 = WT - z7 - z8
            UB = UB78 + S35 + z8s35
            muA, muB = mu(A), mu(B)
            LB = Fr(max(muH, r - pk, muA + muB), r)
            g1 = LB - UB
            g2 = Fr(muA + muB, r) - UB78
            g3 = Fr(muA, r) - (Fr(5, 8) * lam - z7)
            fc7p = max(g1, g2)
            if min_gap_fc7p is None or fc7p < min_gap_fc7p: min_gap_fc7p = fc7p
            if fc7p <= 0: fc7p_only_open.append((H, A, B, float(fc7p)))
            abg_fail = any(gcd(a, b) == 1 for a in A for b in B)
            if abg_fail:
                stats["abg"] += 1; continue
            best = max(g1, g2, g3)
            g1np = Fr(max(muH, muA + muB), r) - UB
            bnp = max(g1np, g2, g3)
            if bnp <= 0 < best: stats["need_pack"] = stats.get("need_pack", 0) + 1
            if bnp > 0 and (np_min is None or bnp < np_min[0]): np_min = (bnp, (H, A, B))
            if fc7p > 0: stats["fc7p"] += 1
            elif g3 > 0: stats["r7"] += 1
            else:
                stats["open"] += 1
                open_cases.append((H, A, B, muH, pk, muA, muB, UB, r * UB, g1, g2, g3))
                continue
            if min_gap is None or best < min_gap:
                min_gap, min_case = best, (H, A, B, muH, pk, muA, muB)
print("cases", stats)
print("FC7' alone: open cases", len(fc7p_only_open), "min FC7' gap", min_gap_fc7p, float(min_gap_fc7p))
for c in fc7p_only_open[:10]: print("  FC7' open:", c)
print("FC7'' min gap over closed cases:", min_gap, float(min_gap), "at", min_case)
for c in open_cases:
    H, A, B, muH, pk, muA, muB, UB, rUB, g1, g2, g3 = c
    print("FC7'' OPEN H=%s A=%s B=%s mu(H)=%d pack=%d muA=%d muB=%d UB=%s r*UB=%s (%.4f) gaps %.6f %.6f %.6f"
          % (H, A, B, muH, pk, muA, muB, UB, rUB, float(rUB), g1, g2, g3))
if np_min: print("no-pack min positive gap:", np_min[0], float(np_min[0]), "at", np_min[1])
# Lemma AS: delta = max over antichains S of proper indices of r*dens(S) - mu(S)
dl = sorted(((r * dens(h) - mu(h), h) for h in ACs if 1 not in h), reverse=True)
print("delta =", dl[0][0], " antichains with loss > 0:", [(h, str(v)) for v, h in dl if v > 0])
print("mu table (antichains):", {h: mu(h) for h in ACs if len(h) >= 2})
print("pack table:", pack_cache)
print("time %.1f s" % (time.time() - t0))
