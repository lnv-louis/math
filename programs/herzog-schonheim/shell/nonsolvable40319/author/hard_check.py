# Second implementation for the refined test: (1) compare the compatibility relation of hard.log (plain
# representatives) with hard3.log (random conjugates); (2) an independent max-weight search over index values;
# (3) hand-level superset check for 20160#1 = A5 x SL(2,7) from Lambda(A5) and Lambda(SL(2,7)) alone.
import sys
from fractions import Fraction as Fr
from math import gcd
from hard import parse
from common2 import HERE

out = []
def say(*a):
    s = " ".join(str(x) for x in a); out.append(s); print(s, flush=True)

def search2(idx, comp, allowed):
    """DFS over distinct index values d1 < d2 < ...: at each value pick no class or one class compatible with
    all chosen. Bound: chosen weight + sum of 1/d over later values that still have a compatible class."""
    vals = sorted(set(idx[v] for v in allowed))
    bycls = {d: [v for v in allowed if idx[v] == d] for d in vals}
    best = [Fr(0), []]
    def rec(k, chosen, w):
        if w > best[0]: best[0], best[1] = w, list(chosen)
        if k == len(vals): return
        live = [d for d in vals[k:] if any(all(comp(v, c) for c in chosen) for v in bycls[d])]
        if w + sum(Fr(1, d) for d in live) <= best[0]: return
        d = vals[k]
        for v in bycls[d]:
            if all(comp(v, c) for c in chosen):
                rec(k + 1, chosen + [v], w + Fr(1, d))
        rec(k + 1, chosen, w)
    rec(0, [], Fr(0))
    return best[0], [idx[v] for v in best[1]]

A = parse(HERE + "hard.log"); B = parse(HERE + "hard3.log"); C = parse(HERE + "hard2.log")
for name in A:
    a, b = A[name], B.get(name)
    same = b is not None and a["idx"] == b["idx"] and a["adj"] == b["adj"]
    say(name, "classes", len(a["idx"]), "relation equal under random conjugation:", same)
groups = dict(A); groups.update(C); groups.update(parse(HERE + "hard4.log"))
for name, g in groups.items():
    idx, adj = g["idx"], g["adj"]
    n = len(idx)
    q = 2 if name in ("10080#1xC2", "S5xL32", "A5xPGL27", "diag") else 3 if name == "10080#1xC3" else None
    allowed = [v for v in range(n) if idx[v] != 1 and idx[v] != q]
    comp = lambda u, v: (adj[u] >> v) & 1 == 1
    val, wit = search2(idx, comp, allowed)
    say(name, "search2 s* =", val, "(%.4f)" % float(val), "excluded index", q, "witness", wit)

# hand-level superset for 20160#1
LA = [5, 6, 10, 12, 15, 20, 30, 60]                       # Lambda(A5)
LB = [7, 8, 14, 16, 21, 24, 28, 42, 48, 56, 84, 112, 168, 336]   # Lambda(SL(2,7)); GAP lattice agrees (Lambda_X)
LZ = sorted(set(a * b for a in LA for b in LB))
def s_brute(L):
    # max weight of pairwise non-coprime subset by enumeration of prime-support families
    sup = {}
    for d in set(L):
        p, x, k = 2, d, set()
        while p * p <= x:
            while x % p == 0: k.add(p); x //= p
            p += 1
        if x > 1: k.add(x)
        sup.setdefault(frozenset(k), Fr(0)); sup[frozenset(k)] += Fr(1, d)
    keys = list(sup); best = Fr(0)
    for m in range(1, 1 << len(keys)):
        ks = [keys[i] for i in range(len(keys)) if m >> i & 1]
        if all(x & y for i, x in enumerate(ks) for y in ks[i + 1:]):
            best = max(best, sum(sup[k] for k in ks))
    return best
s1 = s_brute(LB + LZ); s2 = s_brute(LA + LZ)
say("20160#1 superset: no-Y case s(Lambda(B) u Lambda(A)Lambda(B)) =", s1, "(%.4f)" % float(s1))
say("20160#1 superset: no-X case s(Lambda(A) u Lambda(A)Lambda(B)) =", s2, "(%.4f)" % float(s2))
open(HERE + "hard_check.out", "w").write("\n".join(out) + "\n")
