# Rule B*, method E: DFS over contested index values (ascending), one class or none per index, bitset availability.
# Bound: chosen indices are pairwise non-coprime (coprime indices force HK = G by F1, and such pairs are INC in the
# GAP data anyway), so the still-available indices that can be added form, together with the chosen ones, a pairwise
# non-coprime set; bound = cur + max over maximal pairwise-intersecting families of prime supports (that contain all
# chosen supports) of the available weight in the family.  argv: list of job numbers (1..6)
import sys, time
from fractions import Fraction as Fr
from math import lcm
from itertools import combinations
from bstar import setup, check_clique, OWN
from bstar2 import core
from common_ref import primes_of

JOBS = {1: ("bs1.log", 0, "(20160, 20160#1) G=F=A5xSL(2,7)", "76/105"),
        2: ("bs2.log", 2, "(20160, 10080#1) G=FxC2", "83/105"),
        3: ("bs3.log", 2, "(20160, 10080#1) G=S5xL3(2)", "81/112"),
        4: ("bs4.log", 2, "(20160, 10080#1) G=A5xPGL(2,7)", "26/35"),
        5: ("bs5.log", 2, "(20160, 10080#1) G=diag", "81/112"),
        6: ("bs6.log", 3, "(30240, 10080#1) G=FxC3", "71/84")}

def max_families(sups):
    # all maximal pairwise-intersecting subfamilies of the list sups (frozensets), by Bron-Kerbosch
    nb = {a: set(b for b in sups if b != a and a & b) for a in sups}
    res = []
    def bk(R, P, X):
        if not P and not X: res.append(frozenset(R)); return
        for v in list(P):
            bk(R | {v}, P & nb[v], X & nb[v]); P = P - {v}; X = X | {v}
    bk(set(), set(sups), set())
    return res

NOCORE = "nocore" in sys.argv
def solve_E(cls, inc, V):
    if NOCORE:   # second check: no settled-index reduction, search over every class
        byd = {}
        for v in V: byd.setdefault(cls[v][0], []).append(v)
        contested, free = set(byd), {}
    else:
        byd, contested, free = core(cls, inc, V)
    Lc = 1
    for d in set(cls[v][0] for v in V): Lc = lcm(Lc, d)
    fixedw = sum(Lc // cls[v][0] for v in free.values())
    fixsup = [frozenset(primes_of(cls[v][0])) for v in free.values()]
    ds = sorted(contested)
    verts = [v for d in ds for v in byd[d]]
    pos = {v: i for i, v in enumerate(verts)}
    bad = {v: sum(1 << pos[u] for u in verts if (v, u) in inc) for v in verts}
    dm = {d: sum(1 << pos[v] for v in byd[d]) for d in ds}
    w = {d: Lc // d for d in ds}
    sup = {d: frozenset(primes_of(d)) for d in ds}
    allsups = sorted(set(sup.values()) | set(fixsup), key=lambda s: sorted(s))
    fams = max_families(allsups)
    # the free classes are part of every optimum we build, so families must contain their supports
    fams = [Fm for Fm in fams if all(s in Fm for s in fixsup)]
    famd = [set(d for d in ds if sup[d] in Fm) for Fm in fams]
    best = [0, []]
    nodes = [0]
    def rec(k, avail, cur, chosen, fidx):
        nodes[0] += 1
        if cur > best[0]: best[0], best[1] = cur, list(chosen)
        if k == len(ds): return
        rem = [d for d in ds[k:] if avail & dm[d]]
        bound = cur + max((sum(w[d] for d in rem if d in famd[i]) for i in fidx), default=0)
        if bound <= best[0]: return
        d = ds[k]
        fi2 = [i for i in fidx if d in famd[i]]
        if fi2:
            for v in byd[d]:
                if avail >> pos[v] & 1:
                    chosen.append(v); rec(k + 1, avail & ~bad[v], cur + w[d], chosen, fi2); chosen.pop()
        rec(k + 1, avail, cur, chosen, fidx)
    rec(0, (1 << len(verts)) - 1, 0, [], list(range(len(fams))))
    chosen = list(free.values()) + best[1]
    return Fr(best[0] + fixedw, Lc), chosen, nodes[0], len(verts), len(fams)

if __name__ == "__main__":
    out = []
    for j in [int(a) for a in sys.argv[1:] if a != "nocore"]:
        f, ex, name, claim = JOBS[j]
        n, cls, inc, V, E = setup(f, ex)
        t = time.time()
        val, S, nodes, nv, nf = solve_E(cls, inc, V)
        ds = check_clique(cls, inc, E, S, val)
        s = "%s [E] s*=%s (%.4f) <1:%s claim=%s match=%s core_classes=%d families=%d nodes=%d sec=%.1f idx=%s" % (
            name, val, float(val), val < 1, claim, val == Fr(claim), nv, nf, nodes, time.time() - t, ds)
        print(s, flush=True); out.append(s)
        open(OWN + "bstar_E%s_%d.out" % ("nocore" if NOCORE else "", j), "w").write(s + "\n")
