# Round 2 independent check, part 2. Recomputes the FC7'' verdicts for Q = A5xC4 and A5xC2^2 from
# GAP's subgroup list (export4.g -> *.sub), with new code: own antichains, own mu / pack searches,
# brute-force densities (count multiples below the lcm), crude S35 term (15/4) eps dens(H).
# Shares no code with fincrit*.py. Prints every (H, A, B) that no check closes.
import sys, itertools, time
from fractions import Fraction as Fr
from math import gcd

def lcm(a, b): return a * b // gcd(a, b)
def dens(S):
    S = sorted(set(S)); L = 1
    for s in S: L = lcm(L, s)
    assert L <= 4 * 10**6, L
    hit = bytearray(L)
    for s in S: hit[0::s] = b"\x01" * len(range(0, L, s))
    return Fr(sum(hit), L)

def load(fn):
    with open(fn) as f: lines = f.read().split("\n")
    r, ns = map(int, lines[0].split())
    subs = [list(map(int, lines[1 + i].split())) for i in range(ns)]
    tab = [list(map(int, lines[1 + ns + i].split())) for i in range(r)]
    return r, subs, tab

def run(fn):
    t0 = time.time()
    r, subs, tab = load(fn)
    cos, first = {}, {}
    for K in subs:
        n = r // len(K)
        if n == 1: continue
        first.setdefault(n, set()).add(sum(1 << k for k in K))
        s = cos.setdefault(n, set())
        for g in range(r): s.add(sum(1 << tab[g][k] for k in K))
    idx = sorted(cos)
    C = {n: sorted(cos[n], key=lambda m: m) for n in idx}
    pc = lambda m: bin(m).count("1")
    # antichains under divisibility (nonempty)
    ach = []
    for k in range(1, len(idx) + 1):
        for S in itertools.combinations(idx, k):
            if all(a % b and b % a for a, b in itertools.combinations(S, 2)): ach.append(S)
    mu = {(): 0}
    for S in ach:   # cosets of the largest index last; first coset = a subgroup (left translation)
        order = sorted(S)
        best = [r + 1]
        def go(i, cur):
            if pc(cur) >= best[0]: return
            if i == len(order): best[0] = pc(cur); return
            for m in (first[order[0]] if i == 0 else C[order[i]]): go(i + 1, cur | m)
        go(0, 0); mu[S] = best[0]
    def pack(H):
        ok = [n for n in idx if all(gcd(n, h) > 1 for h in H)]
        best = [0]
        def go(i, used, tot, cap):
            best[0] = max(best[0], tot)
            if i == len(ok) or tot + cap <= best[0]: return
            n = ok[i]; rest = cap - r // n
            for m in C[n]:
                if not m & used: go(i + 1, used | m, tot + r // n, rest)
            go(i + 1, used, tot, rest)
        go(0, 0, 0, sum(r // n for n in ok))
        return best[0]
    PI = Fr(35, 8); W35 = Fr(15, 4) * (Fr(1, 729) + Fr(1, 15625))
    fails = []; ncase = 0; packc = {}
    for H in ach:
        lam = dens(H)
        WT = PI * dens([7 * h for h in H] + [8 * h for h in H])
        subsets = [()] + [c for k in range(1, len(H) + 1) for c in itertools.combinations(H, k)]
        for A in subsets:
            for B in subsets:
                ncase += 1
                if any(gcd(a, b) == 1 for a in A for b in B): continue          # Lemma ABG
                z7 = sum(Fr(1, 7 * h) for h in H if h not in A)
                z8 = sum(Fr(1, 8 * h) for h in H if h not in B)
                UB78 = WT - z7 - z8
                UB = UB78 + W35 * lam
                if Fr(mu[A], r) > PI * lam / 7 - z7: continue                  # Lemma R7
                if Fr(mu[A] + mu[B], r) > UB78: continue
                if Fr(max(mu[H], mu[A] + mu[B]), r) > UB: continue
                if H not in packc: packc[H] = pack(H)
                if 1 - Fr(packc[H], r) > UB: continue
                fails.append((H, A, B, float(UB), mu[H], packc[H]))
    print(f"{fn}: r={r} subgroups={len(subs)} indices={idx} antichains={len(ach)} cases={ncase} "
          f"pack computed for {len(packc)} H ({time.time()-t0:.0f}s)")
    for f in fails: print("  OPEN (H, A, B) =", f[:3], f"UB={f[3]:.5f} -> |T| <= {f[3]*r:.2f}; mu(H)={f[4]} pack={f[5]}")

for fn in sys.argv[1:]: run(fn)
