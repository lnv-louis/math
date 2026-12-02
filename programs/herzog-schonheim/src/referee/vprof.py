"""Independent profile search (referee). A profile: distinct d | n, d >= 3 (or d in a given allowed set),
sum 1/d = 1, pairwise gcd > 1, every 3-/4-subset Z-harmonic (MS Thm B), no MS Prop 4.7 5-subset.
Z-harmonicity is computed by brute force AND by the MS/Sun classification; any disagreement aborts.
Usage: python3 -B vprof.py n [maxlist]   or import search(n, allowed)."""
import sys, time
from math import gcd
from itertools import combinations
from functools import lru_cache

def lcm(a, b): return a * b // gcd(a, b)

@lru_cache(maxsize=None)
def zh_brute(t):
    k = len(t)
    g = [[gcd(t[i], t[j]) for j in range(k)] for i in range(k)]
    mod = []
    for i in range(k):
        L = 1
        for j in range(k):
            if j != i: L = lcm(L, g[i][j])
        mod.append(L)
    m = [0] * k
    def rec(i):
        if i == k: return True
        for x in (range(1) if i == 0 else range(mod[i])):
            if all((x - m[j]) % g[i][j] for j in range(i)):
                m[i] = x
                if rec(i + 1): return True
        return False
    return rec(0)

def zh_class(t):
    """Classification for tuples with all pairwise gcd > 1 (MS proof of Thm B, citing Sun 1992)."""
    k = len(t)
    pg = {(i, j): gcd(t[i], t[j]) for i in range(k) for j in range(i + 1, k)}
    G = lambda i, j: pg[(min(i, j), max(i, j))]
    for a, b, c in combinations(range(k), 3):
        if G(a, b) == G(a, c) == G(b, c) == 2: return False
    if k == 4:
        if all(v == 3 for v in pg.values()): return False
        for i in range(4):
            o = [j for j in range(4) if j != i]
            if all(G(i, j) == 2 for j in o) and all(G(a, b) == 4 for a, b in combinations(o, 2)):
                return False
    return True

def zh(t):
    t = tuple(sorted(t))
    b = zh_brute(t)
    c = zh_class(t)
    if b != c:
        raise SystemExit("ZH MISMATCH %s brute=%s class=%s" % (t, b, c))
    return b

def p47(s):
    s = sorted(s)
    if 3 not in s: return False
    rest = [x for x in s if x != 3]
    for i, a in enumerate(rest):
        if a % 3 or (a // 3) % 2 == 0: continue
        oth = rest[:i] + rest[i + 1:]
        if any(o % 6 for o in oth): continue
        rs = [a // 3] + [o // 6 for o in oth]
        if all(gcd(x, y) == 1 for x, y in combinations(rs, 2)): return True
    return False

def ok_add(D, d):
    if any(gcd(a, d) == 1 for a in D): return False
    for s in combinations(D, 2):
        if not zh(s + (d,)): return False
    for s in combinations(D, 3):
        if not zh(s + (d,)): return False
    if 3 in D or d == 3:
        for s in combinations(D, 4):
            if p47(s + (d,)): return False
    return True

def search(n, allowed=None, cap=None):
    """Exact search: choose distinct d with sum n/d = n. Bitset reachability prune."""
    ds = sorted(d for d in (allowed if allowed is not None else range(3, n + 1)) if d >= 3 and n % d == 0)
    c = [n // d for d in ds]
    N = len(ds)
    reach = [0] * (N + 1)
    reach[N] = 1
    mask = (1 << (n + 1)) - 1
    for j in range(N - 1, -1, -1):
        reach[j] = (reach[j + 1] | (reach[j + 1] << c[j])) & mask
    out = []
    def rec(j, D, T):
        if T == 0:
            out.append(tuple(D)); return
        if cap and len(out) >= cap: return
        for i in range(j, N):
            if not (reach[i] >> T) & 1: return
            if c[i] > T: continue
            d = ds[i]
            if ok_add(tuple(D), d):
                D.append(d); rec(i + 1, D, T - c[i]); D.pop()
    rec(0, [], n)
    return out

if __name__ == "__main__":
    n = int(sys.argv[1]); mx = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    t = time.time()
    P = search(n)
    print(n, "profiles", len(P), "time %.1fs" % (time.time() - t))
    for p in P[:mx]: print(" ", p)
