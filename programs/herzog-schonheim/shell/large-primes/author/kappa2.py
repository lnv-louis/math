# Exact Sun constant kappa(X) for small permutation groups X given by generators.
# kappa(X) = min over nonempty coset families of |union| / (|X| * dens(U [X:L_j] Z)).
# Reduction: one coset per index of a divisibility antichain; first coset = a subgroup (left translation).
# Usage: python3 kappa2.py A5xC2 | SL25 | A5 | S5   (prints full antichain table, sorted by ratio)
import itertools, sys
from fractions import Fraction
from math import gcd

def lcm(a, b): return a*b//gcd(a, b)
def mul(p, q): return tuple(p[q[i]] for i in range(len(q)))

def closure(gens, e):
    S = {e}; fr = [e]
    while fr:
        nf = []
        for x in fr:
            for g in gens:
                y = mul(x, g)
                if y not in S: S.add(y); nf.append(y)
        fr = nf
    return frozenset(S)

def all_subgroups(G, e):
    subs = {closure([g], e) for g in G}
    frontier = set(subs)
    while frontier:
        new = set()
        for H in frontier:
            for g in G:
                if g in H: continue
                K = closure(list(H) + [g], e) if len(H) < 8 else closure(gens_of(H, e) + [g], e)
                if K not in subs: new.add(K)
        subs |= new; frontier = new
    return subs

def gens_of(H, e):
    gens, cur = [], frozenset([e])
    for h in sorted(H):
        if h not in cur:
            gens.append(h); cur = closure(gens, e)
    return gens

def dens(idx):
    tot = Fraction(0); idx = list(idx)
    for k in range(1, len(idx)+1):
        for S in itertools.combinations(idx, k):
            L = 1
            for x in S: L = lcm(L, x)
            tot += Fraction((-1)**(k+1), L)
    return tot

def antichains(vals):
    vals = sorted(vals); res = []
    def rec(i, cur):
        if cur: res.append(tuple(cur))
        for j in range(i, len(vals)):
            v = vals[j]
            if all(v % c and c % v for c in cur):
                rec(j+1, cur+[v])
    rec(0, [])
    return res

def build(name):
    if name == "A5":
        n = 5; gens = [(1,2,0,3,4), (0,1,3,4,2)]
    elif name == "S5":
        n = 5; gens = [(1,0,2,3,4), (1,2,3,4,0)]
    elif name == "A5xC2":
        n = 7; gens = [(1,2,0,3,4,5,6), (0,1,3,4,2,5,6), (0,1,2,3,4,6,5)]
    elif name == "SL25":
        vecs = [(a, b) for a in range(5) for b in range(5) if (a, b) != (0, 0)]
        ix = {v: i for i, v in enumerate(vecs)}
        def perm(M):
            return tuple(ix[((M[0]*v[0]+M[1]*v[1]) % 5, (M[2]*v[0]+M[3]*v[1]) % 5)] for v in vecs)
        n = 24; gens = [perm((1,1,0,1)), perm((0,4,1,0))]
    e = tuple(range(n))
    return closure(gens, e), e

def run(name):
    G, e = build(name); G = sorted(G); N = len(G)
    ix = {g: i for i, g in enumerate(G)}
    subs = all_subgroups(G, e)
    print(name, "order", N, "subgroups", len(subs))
    def mask(S):
        m = 0
        for x in S: m |= 1 << ix[x]
        return m
    cos, firsts = {}, {}
    for H in subs:
        l = N//len(H)
        if l == 1: continue
        firsts.setdefault(l, []).append(mask(H))
        cs = cos.setdefault(l, set())
        for g in G: cs.add(mask([mul(g, h) for h in H]))
    vals = sorted(cos)
    lists = {l: sorted(cos[l]) for l in vals}
    out = []
    for A in antichains(vals):
        d = dens(A); best = [None]
        rest = A[1:]
        def dfs(i, cur):
            c = bin(cur).count('1')
            if best[0] is not None and c >= best[0]: return
            if i == len(rest): best[0] = c; return
            for m in lists[rest[i]]: dfs(i+1, cur | m)
        for m0 in firsts[A[0]]: dfs(0, m0)
        out.append((Fraction(best[0], N)/d, A, best[0], N*d))
    out.sort()
    below = [o for o in out if o[0] < 1]
    for r, A, u, nd in out:
        if r < 1: print(f"  {A}: min_union={u} |X|dens={nd} ratio={r}")
    print(f"  antichains={len(out)} below_1={len(below)} kappa={out[0][0]} ({float(out[0][0]):.4f})")

if __name__ == "__main__":
    for nm in sys.argv[1:]: run(nm)
