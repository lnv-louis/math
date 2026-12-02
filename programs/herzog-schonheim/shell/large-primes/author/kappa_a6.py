# Certify a lower bound kappa(A6) >= THR: no family of cosets (one per index of a divisibility
# antichain I) has |union| < THR * 360 * dens(I). DFS with pruning |cur| >= bound.
# Also reports the exact minimum ratio among antichains where the search completes below 1.
import itertools, sys, time
from fractions import Fraction
from math import gcd
sys.setrecursionlimit(10000)

def lcm(a, b): return a*b//gcd(a, b)
def mul(p, q): return tuple(p[q[i]] for i in range(len(q)))
def sign(p):
    s, seen = 1, [False]*len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, c = i, 0
            while not seen[j]: seen[j] = True; j = p[j]; c += 1
            if c % 2 == 0: s = -s
    return s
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
            if all(v % c and c % v for c in cur): rec(j+1, cur+[v])
    rec(0, [])
    return res

THR = Fraction(sys.argv[1]) if len(sys.argv) > 1 else Fraction(3, 5)
n = 6; e = tuple(range(n))
S6 = list(itertools.permutations(range(n)))
G = sorted(p for p in S6 if sign(p) == 1); N = len(G)
ix = {g: i for i, g in enumerate(G)}
t0 = time.time()
# subgroups: iterative joins from cyclic subgroups
subs = {closure([g], e) for g in G}
fr = set(subs)
while fr:
    new = set()
    for H in fr:
        hs = sorted(H)
        gens = []
        cur = frozenset([e])
        for h in hs:
            if h not in cur: gens.append(h); cur = closure(gens, e)
        for g in G:
            if g in H: continue
            K = closure(gens + [g], e)
            if K not in subs: new.add(K)
    subs |= new; fr = new
print("A6 subgroups:", len(subs), f"({time.time()-t0:.0f}s)")
def inv(p):
    q = [0]*len(p)
    for i, x in enumerate(p): q[x] = i
    return tuple(q)
def mask(S):
    m = 0
    for x in S: m |= 1 << ix[x]
    return m
seen = set(); firsts = {}; cos = {}
for H in subs:
    l = N//len(H)
    if l == 1: continue
    cs = cos.setdefault(l, set())
    for g in G: cs.add(mask([mul(g, h) for h in H]))
    if H not in seen:
        cl = {frozenset(mul(mul(s, h), inv(s)) for h in H) for s in S6}
        seen |= cl
        firsts.setdefault(l, []).append(mask(H))
vals = sorted(cos); lists = {l: sorted(cos[l]) for l in vals}
print("indices:", vals, f"({time.time()-t0:.0f}s)")
worst = (Fraction(10), None)
nodes = 0
for A in antichains(vals):
    d = dens(A)
    bound = THR*N*d          # we look for families with |union| < bound
    best = [None]
    if Fraction(N, A[0]) >= bound:
        continue               # the first (largest) coset alone exceeds the bound
    rest = A[1:]
    def dfs(i, cur):
        global nodes
        nodes += 1
        c = bin(cur).count('1')
        lim = bound if best[0] is None else min(bound, best[0])
        if c >= lim: return
        if i == len(rest): best[0] = c; return
        for m in lists[rest[i]]: dfs(i+1, cur | m)
    for m0 in firsts[A[0]]: dfs(0, m0)
    if best[0] is not None:
        r = Fraction(best[0], N)/d
        print("  below threshold:", A, best[0], r, float(r))
        if r < worst[0]: worst = (r, A)
print(f"nodes={nodes} time={time.time()-t0:.0f}s")
if worst[1] is None: print(f"CERTIFIED: kappa(A6) >= {THR} ({float(THR)})")
else: print("min ratio found below threshold:", worst)
