# Finite criterion FC7 for Prop 6.3' (p = 7) when Q = G/F_7 is a given small group.
# For every antichain H of subgroup indices of Q (H = heads of the non-universal parts J):
#   nu_lo(H) = max( mu(H)/r , 1 - s*(H) )           (Sun-free lower bounds on nu)
#   upper(H) = min( c7*Pi*dens(H) , (1-m)*dens(H) + 2*maxdelta(H)/(8r) )
#   PASS iff nu_lo(H) > upper(H)  (then J nonempty with these heads is impossible).
# mu(S): exact minimum size of a union of cosets, one per index in S (DFS).
# s*(H): max sum 1/lam over sets of distinct indices > 1, pairwise non-coprime and
#        non-coprime to every h in H (universal parts: disjoint from each other and from T).
# maxdelta(H) = max over A subset of H of max(0, r*dens(A) - mu(A)).
# Usage: python3 -B fincrit.py A5 SL25 S5 A5xC2 ...
import itertools, sys, time
from fractions import Fraction
from math import gcd
sys.setrecursionlimit(10000)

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

def gens_of(H, e):
    gens, cur = [], frozenset([e])
    for h in sorted(H):
        if h not in cur:
            gens.append(h); cur = closure(gens, e)
    return gens

def all_subgroups(G, e):
    subs = {closure([g], e) for g in G}
    frontier = set(subs)
    while frontier:
        new = set()
        for H in frontier:
            gh = gens_of(H, e)
            for g in G:
                if g in H: continue
                K = closure(gh + [g], e)
                if K not in subs: new.add(K)
        subs |= new; frontier = new
    return subs

def dens(idx):
    idx = sorted(set(idx))
    idx = [x for x in idx if not any(y != x and x % y == 0 for y in idx)]
    tot = Fraction(0)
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
            if all(v % c and c % v for c in cur): rec(j+1, cur+[v])
    rec(0, [])
    return res

def sym(n):  # generators of S_n on n points
    return [tuple([1, 0] + list(range(2, n))), tuple(list(range(1, n)) + [0])]

def shift(p, k):  # act on points k.. k+len(p)-1
    return tuple(range(k)) + tuple(x + k for x in p)

def direct(g1, n1, g2, n2):
    a = [tuple(list(g) + list(range(n1, n1+n2))) for g in g1]
    b = [tuple(range(n1)) + tuple(x + n1 for x in g) for g in g2]
    return a + b, n1 + n2

A5G = [(1,2,0,3,4), (0,1,3,4,2)]
def cyc(k): return [tuple(list(range(1, k)) + [0])]

def build(name):
    if name == "A5": gens, n = A5G, 5
    elif name == "S5": gens, n = sym(5), 5
    elif name == "S4": gens, n = sym(4), 4          # solvable control
    elif name == "S3xS3": gens, n = direct(sym(3), 3, sym(3), 3)  # solvable control
    elif name == "A6": gens, n = [(1,2,0,3,4,5), (0,1,3,4,5,2)], 6
    elif name == "SL25":
        vecs = [(a, b) for a in range(5) for b in range(5) if (a, b) != (0, 0)]
        ix = {v: i for i, v in enumerate(vecs)}
        def perm(M):
            return tuple(ix[((M[0]*v[0]+M[1]*v[1]) % 5, (M[2]*v[0]+M[3]*v[1]) % 5)] for v in vecs)
        gens, n = [perm((1,1,0,1)), perm((0,4,1,0))], 24
    elif name.startswith("A5xC"):
        k = int(name[4:]); gens, n = direct(A5G, 5, cyc(k), k)
    elif name == "A5xV4":
        g, n = direct(A5G, 5, cyc(2), 2); gens, n = direct(g, n, cyc(2), 2)
    elif name == "A5xS3": gens, n = direct(A5G, 5, sym(3), 3)
    elif name == "S5xC2": gens, n = direct(sym(5), 5, cyc(2), 2)
    else: raise SystemExit("unknown " + name)
    e = tuple(range(n))
    return closure(gens, e), e

PI = Fraction(35, 8)
EPS = Fraction(1, 3**6) + Fraction(1, 5**6)
C7 = Fraction(1, 7) + Fraction(6, 7)*(Fraction(1, 8) + EPS)
MARG = Fraction(29, 256) - Fraction(3, 32) - PI*EPS
assert MARG == Fraction(7727329, 583200000)

def sstar(H, inds):
    cand = [l for l in inds if all(gcd(l, h) > 1 for h in H)]
    best = [Fraction(0)]
    def rec(i, cur, w):
        if w > best[0]: best[0] = w
        for j in range(i, len(cand)):
            l = cand[j]
            if all(gcd(l, c) > 1 for c in cur): rec(j+1, cur+[l], w + Fraction(1, l))
    rec(0, [], Fraction(0))
    return best[0]

def run(name, verbose):
    t0 = time.time()
    G, e = build(name); G = sorted(G); r = len(G)
    ix = {g: i for i, g in enumerate(G)}
    subs = all_subgroups(G, e)
    def mask(S):
        m = 0
        for x in S: m |= 1 << ix[x]
        return m
    cos, firsts = {}, {}
    for H in subs:
        l = r//len(H)
        if l == 1: continue
        firsts.setdefault(l, []).append(mask(H))
        cs = cos.setdefault(l, set())
        for g in G: cs.add(mask([mul(g, h) for h in H]))
    inds = sorted(cos)
    lists = {l: sorted(cos[l]) for l in inds}
    print(f"{name}: r={r} subgroups={len(subs)} indices={inds} ({time.time()-t0:.0f}s)")
    mu = {(1,): r}
    for S in antichains(inds):
        best = [None]; rest = S[1:]
        def dfs(i, cur):
            c = bin(cur).count('1')
            if best[0] is not None and c >= best[0]: return
            if i == len(rest): best[0] = c; return
            for m in lists[rest[i]]: dfs(i+1, cur | m)
        for m0 in firsts[S[0]]: dfs(0, m0)
        mu[S] = best[0]
    delta = {S: max(0, r*dens(S) - mu[S]) for S in mu}
    def pack(H):
        # max total size of pairwise disjoint cosets with distinct indices, each index
        # non-coprime to every h in H (exact DFS; universal images are such a family).
        allowed = [l for l in inds if all(gcd(l, h) > 1 for h in H)]
        allowed.sort()  # small index = big coset first
        sizes = [r//l for l in allowed]
        suffix = [0]*(len(allowed)+1)
        for i in range(len(allowed)-1, -1, -1): suffix[i] = suffix[i+1] + sizes[i]
        best = [0]
        def dfs(i, used, tot):
            if tot > best[0]: best[0] = tot
            if i == len(allowed) or tot + suffix[i] <= best[0]: return
            for m in lists[allowed[i]]:
                if not (m & used): dfs(i+1, used | m, tot + sizes[i])
            dfs(i+1, used, tot)
        dfs(0, 0, 0)
        return best[0]
    fails = []; npass = 0; worst = None
    for H in sorted(mu, key=lambda s: (len(s), s)):
        d = dens(H)
        cap = 1 - sstar(H, inds)
        nlo = max(Fraction(mu[H], r), cap)
        md = max([delta[A] for k in range(1, len(H)+1) for A in itertools.combinations(H, k)] + [0])
        up1 = C7*PI*d
        up2 = (1-MARG)*d + 2*md/(8*r)
        up = min(up1, up2)
        if nlo <= up:  # s* too weak: exact disjoint packing of universal images
            cap = max(cap, 1 - Fraction(pack(H), r))
            nlo = max(nlo, cap)
        ok = nlo > up
        gap = nlo - up
        if worst is None or gap < worst[0]: worst = (gap, H)
        if ok: npass += 1
        else: fails.append((H, d, mu[H], cap, md, up1, up2))
        if verbose or not ok:
            print(f"  H={H} dens={d} mu={mu[H]} cap={cap} nu_lo={float(nlo):.4f} maxdelta={md} "
                  f"up_count={float(up1):.4f} up_63={float(up2):.4f} {'PASS' if ok else 'FAIL'}")
    print(f"  antichains={len(mu)} pass={npass} fail={len(fails)} min_gap={float(worst[0]):.5f} at H={worst[1]} "
          f"({time.time()-t0:.0f}s)")
    return fails

if __name__ == "__main__":
    args = sys.argv[1:]
    verbose = "-v" in args
    for nm in [a for a in args if a != "-v"]: run(nm, verbose)
