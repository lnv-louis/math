# Exact-weight finite criterion FC7' for Prop 6.3' (p = 7), Q = G/F_7 a given small group.
# For every antichain H of subgroup indices of Q (minimal heads of the non-universal parts J)
# and all A, B subsets of H (minimal heads carrying a part of local index exactly 7, resp. 8):
#   LB   = max( mu(H)/r , 1 - pack(H)/r , (mu(A)+mu(B))/r )        lower bound for nu
#   UB78 = W(T) - w(Z7out) - w(Z8out)                                 upper bound for W(V78)
#   UB   = UB78 + W(S35_0 \ T) + w(Z8out & S35_0)                     upper bound for nu
#   contradiction iff LB > UB or (mu(A)+mu(B))/r > UB78.
# Sets (Menon section 6, as integers via v(.)): U = up(H), T = up(7H) u up(8H),
# D = (up(7H) n up(8H)) \ up(56H), Z7 = 7(H\A), Z8 = 8(H\B), Zout = Z \ D,
# S35_0 = points of up(729H) u up(15625H) with 7-exponent 0 (heads are 7'-numbers).
# Usage: python3 -B fincrit2.py [-v] A5 S5 A5xC4 ...
import itertools, sys, time
from fractions import Fraction
from math import gcd
import fincrit as fc

PI = Fraction(35, 8)
USE_T = False   # set by -T
CRUDE35 = False  # set by -c35

def minimal(S):
    S = sorted(set(S))
    return [x for x in S if not any(y != x and x % y == 0 for y in S)]

_dc = {}
def dens(S):
    S = tuple(minimal(S))
    if S in _dc: return _dc[S]
    tot = Fraction(0)
    for k in range(1, len(S)+1):
        for C in itertools.combinations(S, k):
            L = 1
            for x in C: L = fc.lcm(L, x)
            tot += Fraction((-1)**(k+1), L)
    _dc[S] = tot
    return tot

def inup(x, S): return any(x % s == 0 for s in S)

def check(H, A, B, mu, r, packv):
    H7 = [7*h for h in H]; H8 = [8*h for h in H]; H56 = [56*h for h in H]
    WT = PI*dens(H7 + H8)
    inD = lambda x: inup(x, H7) and inup(x, H8) and not inup(x, H56)
    Z7out = [7*h for h in H if h not in A and not inD(7*h)]
    Z8out = [8*h for h in H if h not in B and not inD(8*h)]
    X35 = [729*h for h in H] + [15625*h for h in H]
    S35 = lambda x: inup(x, X35)   # 8h has 7-exponent 0
    W35 = Fraction(6, 7)*PI*(dens(X35 + H8) - dens(H8))
    wz = sum(Fraction(1, z) for z in Z7out) + sum(Fraction(1, z) for z in Z8out)
    UB78 = WT - wz
    if CRUDE35:   # Menon's bound W(V35) <= (6/7) eps W(U) instead of the exact S35 term
        UB = UB78 + Fraction(6, 7)*(Fraction(1, 729) + Fraction(1, 15625))*PI*dens(H)
    else:
        UB = UB78 + W35 + sum(Fraction(1, z) for z in Z8out if S35(z))
    muA = mu[tuple(A)] if A else 0
    muB = mu[tuple(B)] if B else 0
    LB = max(Fraction(mu[H], r), 1 - Fraction(packv, r), Fraction(muA + muB, r))
    ok = LB > UB or Fraction(muA + muB, r) > UB78
    return ok, LB, UB, Fraction(muA + muB, r), UB78

def run(name, verbose):
    t0 = time.time()
    G, e = fc.build(name); G = sorted(G); r = len(G)
    ix = {g: i for i, g in enumerate(G)}
    subs = fc.all_subgroups(G, e)
    def mask(S):
        m = 0
        for x in S: m |= 1 << ix[x]
        return m
    cos, firsts = {}, {}
    for K in subs:
        l = r//len(K)
        if l == 1: continue
        firsts.setdefault(l, []).append(mask(K))
        cs = cos.setdefault(l, set())
        for g in G: cs.add(mask([fc.mul(g, h) for h in K]))
    inds = sorted(cos)
    lists = {l: sorted(cos[l]) for l in inds}
    mu = {(1,): r}
    for S in fc.antichains(inds):
        best = [None]; rest = S[1:]
        def dfs(i, cur):
            c = bin(cur).count('1')
            if best[0] is not None and c >= best[0]: return
            if i == len(rest): best[0] = c; return
            for m in lists[rest[i]]: dfs(i+1, cur | m)
        for m0 in firsts[S[0]]: dfs(0, m0)
        mu[S] = best[0]
    def pack(H):
        allowed = sorted(l for l in inds if all(gcd(l, h) > 1 for h in H))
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
    def packT(H):
        # L* = min over realizations T0 (one coset per head in H) of max(|T0|, r - pack avoiding T0).
        # Universal images are disjoint from T >= T0, so |T| >= L*. Returns r - L* (as a 'pack').
        allowed = sorted(l for l in inds if all(gcd(l, h) > 1 for h in H))
        sizes = [r//l for l in allowed]
        suffix = [0]*(len(allowed)+1)
        for i in range(len(allowed)-1, -1, -1): suffix[i] = suffix[i+1] + sizes[i]
        def pack_avoid(T0, cap):
            best = [0]
            def dfs(i, used, tot):
                if tot > best[0]: best[0] = tot
                if best[0] >= cap or i == len(allowed) or tot + suffix[i] <= best[0]: return
                for m in lists[allowed[i]]:
                    if not (m & used): dfs(i+1, used | m, tot + sizes[i])
                dfs(i+1, used, tot)
            dfs(0, T0, 0)
            return best[0]
        best = [r]; rest = H[1:]; cnt = [0]
        def dfs(i, cur):
            c = bin(cur).count('1')
            if c >= best[0]: return
            if i == len(rest):
                cnt[0] += 1
                p = pack_avoid(cur, r - c)
                best[0] = min(best[0], max(c, r - p))
                return
            for m in lists[rest[i]]: dfs(i+1, cur | m)
        for m0 in firsts[H[0]]: dfs(0, m0)
        print(f"    packT H={H}: L*={best[0]} over {cnt[0]} realizations")
        return r - best[0]
    print(f"{name}: r={r} subgroups={len(subs)} indices={inds} ({time.time()-t0:.0f}s)")
    nH = nfail = ncase = npack = 0; worst = None; ptv = {}
    for H in sorted(mu, key=lambda s: (len(s), s)):
        nH += 1
        pv = None
        subsets = [()] + [C for k in range(1, len(H)+1) for C in itertools.combinations(H, k)]
        for A in subsets:
            for B in subsets:
                ncase += 1
                ok, LB, UB, ab, UB78 = check(H, A, B, mu, r, r)   # first without packing
                if not ok:
                    if pv is None: pv = pack(H)
                    npack += 1
                    ok, LB, UB, ab, UB78 = check(H, A, B, mu, r, pv)
                if not ok and USE_T:   # slow: T-aware packing (flag -T)
                    if ptv.get(H) is None: ptv[H] = packT(H)
                    ok, LB, UB, ab, UB78 = check(H, A, B, mu, r, ptv[H])
                gap = max(LB - UB, ab - UB78)
                if worst is None or gap < worst[0]: worst = (gap, H, A, B)
                if not ok:
                    nfail += 1
                    print(f"  FAIL H={H} A={A} B={B} LB={float(LB):.5f} UB={float(UB):.5f} "
                          f"(muA+muB)/r={float(ab):.5f} UB78={float(UB78):.5f}")
                elif verbose and A == H and B == ():
                    print(f"  ok H={H} A={A} B={B} LB={float(LB):.5f} UB={float(UB):.5f}")
    print(f"  antichains={nH} cases(H,A,B)={ncase} needed_pack={npack} fail={nfail} "
          f"crude35={CRUDE35} min_gap={float(worst[0]):.5f} "
          f"at H={worst[1]} A={worst[2]} B={worst[3]} ({time.time()-t0:.0f}s)")

if __name__ == "__main__":
    args = sys.argv[1:]
    verbose = "-v" in args
    USE_T = "-T" in args
    CRUDE35 = "-c35" in args
    for nm in [a for a in args if a not in ("-v", "-T", "-c35")]: run(nm, verbose)
