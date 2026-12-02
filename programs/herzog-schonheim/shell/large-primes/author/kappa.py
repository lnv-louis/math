# kappa(X) = min over nonempty coset families in X of |union| / (|X| * dens(U [X:L_j]Z)).
# Exact search for X = A5 (and optionally S5). One coset per index of a divisibility antichain
# suffices (extra cosets keep dens, grow the union). First coset fixed up to translation+conjugacy.
import itertools, sys
from fractions import Fraction
from math import gcd

def lcm(a, b): return a * b // gcd(a, b)

def compose(p, q):  # (p*q)(x) = p(q(x))
    return tuple(p[q[i]] for i in range(len(q)))

def sign(p):
    s, seen = 1, [False]*len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, c = i, 0
            while not seen[j]:
                seen[j] = True; j = p[j]; c += 1
            if c % 2 == 0: s = -s
    return s

def group(n, alt):
    return [p for p in itertools.permutations(range(n)) if (not alt or sign(p) == 1)]

def closure(gens, e):
    S = {e}; frontier = [e]
    while frontier:
        nf = []
        for x in frontier:
            for g in gens:
                y = compose(x, g)
                if y not in S:
                    S.add(y); nf.append(y)
        frontier = nf
    return frozenset(S)

def subgroups(G):
    e = tuple(range(len(G[0])))
    subs = set()
    for a in G:
        for b in G:
            subs.add(closure([a, b], e))
    return list(subs)

def dens(idx):
    # density of union of l Z, l in idx, by inclusion-exclusion
    idx = list(idx); tot = Fraction(0)
    for k in range(1, len(idx)+1):
        for S in itertools.combinations(idx, k):
            L = 1
            for x in S: L = lcm(L, x)
            tot += Fraction((-1)**(k+1), L)
    return tot

def antichains(vals):
    vals = sorted(vals); res = []
    for k in range(1, len(vals)+1):
        for S in itertools.combinations(vals, k):
            if all(not (a % b == 0 or b % a == 0) for a, b in itertools.combinations(S, 2)):
                res.append(S)
    return res

def run(n, alt):
    G = group(n, alt); N = len(G)
    idxG = {g: i for i, g in enumerate(G)}
    subs = subgroups(G)
    # cosets as bitmasks
    def mask(S):
        m = 0
        for x in S: m |= 1 << idxG[x]
        return m
    cos_by_index = {}
    for H in subs:
        l = N // len(H)
        if l == 1: continue
        cs = set()
        for g in G:
            cs.add(mask([compose(g, h) for h in H]))
        cos_by_index.setdefault(l, set()).update(cs)
    # conjugacy reps of subgroups per index (for the fixed first coset)
    def conj(H, g):
        gi = tuple(sorted(range(n), key=lambda i: g[i]))
        return frozenset(compose(compose(g, h), gi) for h in H)
    reps = {}
    seen = set()
    for H in subs:
        if H in seen: continue
        cl = {conj(H, g) for g in group(n, False)}
        seen |= cl
        l = N // len(H)
        if l > 1: reps.setdefault(l, []).append(mask(H))
    vals = sorted(cos_by_index)
    best = (Fraction(10), None)
    results = []
    for A in antichains(vals):
        d = dens(A)
        bestA = None
        first = A[0]; rest = A[1:]
        lists = [sorted(cos_by_index[l]) for l in rest]
        for m0 in reps[first]:
            # DFS minimizing popcount of union
            def dfs(i, cur):
                nonlocal bestA
                c = bin(cur).count('1')
                if bestA is not None and c >= bestA: return
                if i == len(rest):
                    bestA = c; return
                for m in lists[i]:
                    dfs(i+1, cur | m)
            dfs(0, m0)
        ratio = Fraction(bestA, N) / d
        results.append((A, bestA, d, ratio))
        if ratio < best[0]: best = (ratio, A)
    for A, u, d, r in sorted(results, key=lambda t: t[3])[:12]:
        print(f"antichain={A} min_union={u} N*dens={N*d} ratio={r} ~{float(r):.4f}")
    print("kappa =", best[0], float(best[0]), "at", best[1])

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "A5"
    if which == "A5": run(5, True)
    elif which == "S5": run(5, False)
    elif which == "A4": run(4, True)
    elif which == "S4": run(4, False)
