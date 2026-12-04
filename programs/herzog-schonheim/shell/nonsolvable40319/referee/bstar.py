# Rule B*: s*(G;E) = max sum 1/[G:H] over sets of subgroup classes with pairwise distinct indices,
# pairwise compatible (HK != G), avoiding E. Data from bs*.log (own GAP). Two independent searches.
import re, sys, time
from fractions import Fraction as Fr
from math import lcm
OWN = __file__.rsplit("/", 1)[0] + "/"

def load(f):
    n, cls, inc, res = None, {}, set(), None
    for line in open(OWN + f):
        m = re.match(r"GROUP .* size=(\d+) ncls=(\d+)", line)
        if m: n, ncls = int(m.group(1)), int(m.group(2))
        m = re.match(r"RESIDUUM size=(\d+)", line)
        if m: res = int(m.group(1))
        m = re.match(r"C (\d+) (\d+) normal=(\w+)", line)
        if m: cls[int(m.group(1))] = (n // int(m.group(2)), m.group(3) == "true")
        m = re.match(r"INC (\d+) (\d+)", line)
        if m: inc.add((int(m.group(1)), int(m.group(2)))); inc.add((int(m.group(2)), int(m.group(1))))
    assert "DONE" in open(OWN + f).read() and len(cls) == ncls
    return n, cls, inc, res

def setup(f, excl_index):
    n, cls, inc, res = load(f)
    # E: G (index 1) and the residuum F if it has index excl_index (must be the unique normal class there)
    E = [i for i, (d, nor) in cls.items() if d == 1]
    if excl_index:
        fx = [i for i, (d, nor) in cls.items() if d == excl_index]
        assert n // excl_index == res and len(fx) == 1 and cls[fx[0]][1], (f, fx)
        E += fx
    V = sorted((i for i in cls if i not in E), key=lambda i: (cls[i][0], i))
    return n, cls, inc, V, E

def method_A(cls, inc, V):
    # DFS over index values (ascending); pick one class per index or none; bound = sum of still-available indices
    byd = {}
    for v in V: byd.setdefault(cls[v][0], []).append(v)
    ds = sorted(byd)
    Lc = 1
    for d in ds: Lc = lcm(Lc, d)
    w = {d: Lc // d for d in ds}
    best = [0, []]
    def rec(k, chosen, cur):
        if cur > best[0]: best[0], best[1] = cur, list(chosen)
        if k == len(ds): return
        bound = cur
        for d in ds[k:]:
            if any(all((v, c) not in inc for c in chosen) for v in byd[d]): bound += w[d]
        if bound <= best[0]: return
        d = ds[k]
        for v in byd[d]:
            if all((v, c) not in inc for c in chosen):
                chosen.append(v); rec(k + 1, chosen, cur + w[d]); chosen.pop()
        rec(k + 1, chosen, cur)
    rec(0, [], 0)
    return Fr(best[0], Lc), best[1]

def method_B(cls, inc, V):
    # Ostergard-style weighted clique: vertices by decreasing weight, c[i] = best clique within V[i:]
    # adjacency: different index and compatible
    Vs = sorted(V, key=lambda v: (-Fr(1, cls[v][0]), v))
    N = len(Vs)
    wt = [Fr(1, cls[v][0]) for v in Vs]
    adj = [set(j for j in range(N) if j != i and cls[Vs[i]][0] != cls[Vs[j]][0] and (Vs[i], Vs[j]) not in inc) for i in range(N)]
    c = [Fr(0)] * N
    best = [Fr(0), None]
    def expand(cand, cur, clique, i0):
        if not cand:
            if cur > best[0]: best[0], best[1] = cur, list(clique)
            return True
        # bound by remaining weight with c[] bound
        cand = sorted(cand)
        total = sum(wt[j] for j in cand)
        for idx, j in enumerate(cand):
            if cur + total <= best[0]: return False
            if cur + wt[j] + c[j] - wt[j] * 0 <= best[0] and cur + c[j] <= best[0]: return False
            clique.append(j)
            found = expand([x for x in cand[idx + 1:] if x in adj[j]], cur + wt[j], clique, i0)
            clique.pop()
            total -= wt[j]
            if found and i0 is not None: return True
        if cur > best[0]: best[0], best[1] = cur, list(clique)
        return False
    for i in range(N - 1, -1, -1):
        expand([j for j in range(i + 1, N) if j in adj[i]], wt[i], [i], i)
        c[i] = best[0]
    return best[0], [Vs[j] for j in best[1]]

def check_clique(cls, inc, E, S, val):
    ds = [cls[v][0] for v in S]
    assert len(set(ds)) == len(ds) and not set(S) & set(E)
    assert all((a, b) not in inc for a in S for b in S if a != b)
    assert sum(Fr(1, d) for d in ds) == val
    return sorted(ds)

if __name__ == "__main__":
    jobs = [("bs1.log", 0, "(20160, 20160#1) G=F=A5xSL(2,7)", "76/105"),
            ("bs2.log", 2, "(20160, 10080#1) G=FxC2", "83/105"),
            ("bs3.log", 2, "(20160, 10080#1) G=S5xL3(2)", "81/112"),
            ("bs4.log", 2, "(20160, 10080#1) G=A5xPGL(2,7)", "26/35"),
            ("bs5.log", 2, "(20160, 10080#1) G=diag", "81/112"),
            ("bs6.log", 3, "(30240, 10080#1) G=FxC3", "71/84")]
    out = []
    for f, ex, name, claim in jobs:
        n, cls, inc, V, E = setup(f, ex)
        t = time.time(); a, Sa = method_A(cls, inc, V); ta = time.time() - t
        t = time.time(); b, Sb = method_B(cls, inc, V); tb = time.time() - t
        da = check_clique(cls, inc, E, Sa, a); db = check_clique(cls, inc, E, Sb, b)
        # plain F1S-type value without compatibility (distinct indices only, pairwise non-coprime not imposed)
        s = "%s: classes=%d E=%s nINCpairs=%d s*_A=%s s*_B=%s agree=%s <1:%s claim=%s match=%s | clique_A idx=%s (%.1fs) clique_B idx=%s (%.1fs)" % (
            name, len(cls), E, len(inc) // 2, a, b, a == b, a < 1, claim, a == Fr(claim), da, ta, db, tb)
        print(s, flush=True); out.append(s)
    open(OWN + "bstar.out", "w").write("\n".join(out) + "\n")
