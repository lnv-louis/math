# Rule B*, faster. Exact integers (weights Lc/d), bitset adjacency.
#  Reduction (proved in bstar2 header): index d is "settled" if it has a class with no INC partner among classes at
#  contested indices; a best set may take that class, it conflicts with nothing that can be chosen elsewhere.
#  (Iterated to a fixed point; every settled index contributes 1/d.)
#  method C: weighted-colouring branch and bound (Tomita/Kumlander style) on the contested core.
#  method D: DFS over contested index values, one class or none per index, availability bound (no reduction trick
#            beyond the same core); and a full-graph run of method C without the reduction, as a third check.
import sys, time
from fractions import Fraction as Fr
from math import lcm
from bstar import setup, check_clique, OWN

def core(cls, inc, V):
    byd = {}
    for v in V: byd.setdefault(cls[v][0], []).append(v)
    contested, free = set(byd), {}
    while True:
        cv = set(v for d in contested for v in byd[d])
        newly = {}
        for d in contested:
            for v in byd[d]:
                if not any((v, u) in inc for u in cv):
                    newly[d] = v; break
        if not newly: break
        free.update(newly); contested -= set(newly)
    return byd, contested, free

def mwc_colour(verts, w, adj):
    # verts: list of ids 0..N-1, w: int weights, adj: list of bitmasks
    best = [0, 0]
    def expand(cand, cur, cl):
        if not cand:
            if cur > best[0]: best[0], best[1] = cur, cl
            return
        # greedy colouring by decreasing weight
        vs = []
        m = cand
        while m:
            b = m & -m; vs.append(b.bit_length() - 1); m ^= b
        vs.sort(key=lambda v: -w[v])
        colours = []      # (mask of members, maxw)
        order = []
        for v in vs:
            for k, (mm, mw) in enumerate(colours):
                if not (adj[v] & mm):
                    colours[k] = (mm | (1 << v), mw); order.append((k, v)); break
            else:
                colours.append((1 << v, w[v])); order.append((len(colours) - 1, v))
        order.sort()
        # prefix bound by colour index
        cb, acc = {}, 0
        for k, (mm, mw) in enumerate(colours):
            acc += mw; cb[k] = acc
        if cur > best[0]: best[0], best[1] = cur, cl
        for k, v in reversed(order):
            if cur + cb[k] <= best[0]: return
            expand(cand & adj[v], cur + w[v], cl | (1 << v))
            cand &= ~(1 << v)
    expand((1 << len(verts)) - 1, 0, 0)
    S = [i for i in range(len(verts)) if best[1] >> i & 1]
    return best[0], S

def solve_C(cls, inc, V, use_core=True):
    if use_core:
        byd, contested, free = core(cls, inc, V)
        verts = [v for d in sorted(contested) for v in byd[d]]
        fixed = list(free.values())
    else:
        verts, fixed = list(V), []
    ds = sorted(set(cls[v][0] for v in V))
    Lc = 1
    for d in ds: Lc = lcm(Lc, d)
    N = len(verts)
    w = [Lc // cls[v][0] for v in verts]
    adj = [0] * N
    for i in range(N):
        for j in range(N):
            if i != j and cls[verts[i]][0] != cls[verts[j]][0] and (verts[i], verts[j]) not in inc:
                adj[i] |= 1 << j
    val, S = mwc_colour(verts, w, adj)
    chosen = fixed + [verts[i] for i in S]
    return Fr(val + sum(Lc // cls[v][0] for v in fixed), Lc), chosen, N

def solve_D(cls, inc, V):
    byd, contested, free = core(cls, inc, V)
    ds = sorted(contested)
    verts = [v for d in ds for v in byd[d]]
    pos = {v: i for i, v in enumerate(verts)}
    Lc = 1
    for d in set(cls[v][0] for v in V): Lc = lcm(Lc, d)
    full = (1 << len(verts)) - 1
    bad = {v: sum(1 << pos[u] for u in verts if (v, u) in inc) for v in verts}
    dm = {d: sum(1 << pos[v] for v in byd[d]) for d in ds}
    w = {d: Lc // d for d in ds}
    best = [0, []]
    def rec(k, avail, cur, chosen):
        if cur > best[0]: best[0], best[1] = cur, list(chosen)
        if k == len(ds): return
        bound = cur + sum(w[d] for d in ds[k:] if avail & dm[d])
        if bound <= best[0]: return
        d = ds[k]
        for v in byd[d]:
            if avail >> pos[v] & 1:
                chosen.append(v); rec(k + 1, avail & ~bad[v], cur + w[d], chosen); chosen.pop()
        rec(k + 1, avail, cur, chosen)
    rec(0, full, 0, [])
    chosen = list(free.values()) + best[1]
    return Fr(best[0] + sum(Lc // cls[v][0] for v in free.values()), Lc), chosen

if __name__ == "__main__":
    jobs = [("bs1.log", 0, "(20160, 20160#1) G=F=A5xSL(2,7)", "76/105"),
            ("bs2.log", 2, "(20160, 10080#1) G=FxC2", "83/105"),
            ("bs3.log", 2, "(20160, 10080#1) G=S5xL3(2)", "81/112"),
            ("bs4.log", 2, "(20160, 10080#1) G=A5xPGL(2,7)", "26/35"),
            ("bs5.log", 2, "(20160, 10080#1) G=diag", "81/112"),
            ("bs6.log", 3, "(30240, 10080#1) G=FxC3", "71/84")]
    which = sys.argv[1:] or ["C", "D"]
    out = []
    for f, ex, name, claim in jobs:
        n, cls, inc, V, E = setup(f, ex)
        res = {}
        for mth in which:
            t = time.time()
            if mth == "C": val, S, N = solve_C(cls, inc, V)
            elif mth == "Cfull": val, S, N = solve_C(cls, inc, V, use_core=False)
            else: val, S = solve_D(cls, inc, V)
            ds = check_clique(cls, inc, E, S, val)
            res[mth] = val
            s = "%s [%s] s*=%s (%.4f) <1:%s claim=%s match=%s sec=%.1f idx=%s" % (
                name, mth, val, float(val), val < 1, claim, val == Fr(claim), time.time() - t, ds)
            print(s, flush=True); out.append(s)
        out.append("%s agree=%s" % (name, len(set(res.values())) == 1))
    open(OWN + "bstar_%s.out" % "_".join(which), "w").write("\n".join(out) + "\n")
