# Refined index test on whole groups (hard.log from hard.g / hard2.g).
# comp(H,K) <=> HK <> G <=> two left cosets xH, yK can be disjoint (x^-1 y in HK otherwise).
# s*(G; excluded) = max sum 1/[G:H] over sets of subgroup classes that are pairwise comp, have pairwise distinct
# indices, and avoid the excluded classes. A distinct-index coset partition avoiding them has sum exactly 1.
import sys, re
from fractions import Fraction as Fr
from common2 import HERE, s_value, s_value_elem

def parse(path):
    G, cur = {}, None
    for line in open(path):
        if line.startswith("G "):
            name = line.split()[1]; cur = G[name] = dict(cont={}, rows={}); continue
        if cur is None: continue
        if line.startswith("IDX "):
            cur["idx"] = [int(x) for x in line[4:].strip().strip("[]").replace(" ", "").split(",")]
        elif line.startswith("CONT "):
            _, sz, bits = line.split(); cur["cont"][int(sz)] = [c == "1" for c in bits]
        elif line.startswith("R "):
            p = line.split(); cur["rows"][int(p[1]) - 1] = p[2] if len(p) > 2 else ""
        elif line.startswith("END "):
            cur["done"] = True
    for name, g in G.items():
        n = len(g["idx"])
        adj = [0] * n
        for i in range(n):
            row = g["rows"][i]
            assert len(row) == n - 1 - i
            for k, c in enumerate(row):
                if c == "1":
                    j = i + 1 + k
                    adj[i] |= 1 << j; adj[j] |= 1 << i
        g["adj"] = adj
    return G

def max_clique(idx, adj, allowed):
    """max sum 1/idx over pairwise-adjacent sets with distinct indices, within 'allowed' (list of vertices)."""
    order = sorted(allowed, key=lambda v: idx[v])
    pos = {v: i for i, v in enumerate(order)}
    best = [Fr(0), []]
    def bound(P):
        seen, b = set(), Fr(0)
        x = P
        while x:
            v = (x & -x).bit_length() - 1; x &= x - 1
            if idx[v] not in seen: seen.add(idx[v]); b += Fr(1, idx[v])
        return b
    same = {}
    for v in allowed: same.setdefault(idx[v], 0); same[idx[v]] |= 1 << v
    nodes = [0]
    def rec(R, w, P):
        nodes[0] += 1
        if w > best[0]: best[0], best[1] = w, list(R)
        if not P: return
        if w + bound(P) <= best[0]: return
        # branch on vertices in index order
        x = P
        cand = []
        while x:
            v = (x & -x).bit_length() - 1; x &= x - 1; cand.append(v)
        cand.sort(key=lambda v: idx[v])
        for v in cand:
            if not (P >> v) & 1: continue
            if w + bound(P) <= best[0]: return
            rec(R + [v], w + Fr(1, idx[v]), P & adj[v] & ~same[idx[v]])
            P &= ~(1 << v)
    P0 = 0
    for v in allowed: P0 |= 1 << v
    rec([], Fr(0), P0)
    return best[0], sorted(idx[v] for v in best[1]), nodes[0]

if __name__ == "__main__":
    path = HERE + (sys.argv[1] if len(sys.argv) > 1 else "hard.log")
    G = parse(path)
    out = []
    def say(*a):
        s = " ".join(str(x) for x in a); out.append(s); print(s, flush=True)
    for line in open(path):
        if line.startswith(("ID", "CHECK", "DONE")): say(line.strip())
    for name, g in G.items():
        if not g.get("done"): say(name, "INCOMPLETE"); continue
        idx, adj = g["idx"], g["adj"]
        n = len(idx)
        excl = set(v for v in range(n) if idx[v] == 1)
        q = None
        if name in ("10080#1xC2", "S5xL32", "A5xPGL27", "diag"): q = 2
        if name.startswith("10080#1xC3"): q = 3
        if q:
            qs = [v for v in range(n) if idx[v] == q]
            say(name, "classes of index", q, ":", len(qs), "(the perfect residuum F: Lemma I%d)" % q)
            excl |= set(qs)
        allowed = [v for v in range(n) if v not in excl]
        plain = s_value(sorted(set(idx[v] for v in allowed)))[0]
        val, wit, nodes = max_clique(idx, adj, allowed)
        say(name, "|G|/|H| classes=%d" % n, "plain s(Lambda minus excluded)=%s (%.4f)" % (plain, float(plain)),
            "refined s*=%s (%.4f)" % (val, float(val)), "<1" if val < 1 else ">=1", "witness indices", wit, "nodes", nodes)
        if name == "20160#1":
            cA, cB = g["cont"][60], g["cont"][336]   # contains A5 x 1, contains 1 x SL(2,7)
            X = [v for v in range(n) if cA[v] and not cB[v] and idx[v] > 1]
            Y = [v for v in range(n) if cB[v] and not cA[v] and idx[v] > 1]
            Z = [v for v in range(n) if not cA[v] and not cB[v]]
            bad = [(x, y) for x in X for y in Y if (adj[x] >> y) & 1]
            say("20160#1 types: X(>=A5x1)=%d Y(>=1xSL27)=%d Z=%d; X-Y pairs with HK<>G: %d" % (len(X), len(Y), len(Z), len(bad)))
            LZ = sorted(set(idx[v] for v in Z))
            LX = sorted(set(idx[v] for v in X)); LY = sorted(set(idx[v] for v in Y))
            say("  Lambda_X =", LX); say("  Lambda_Y =", LY); say("  min Lambda_Z =", LZ[:8], "count", len(LZ))
            for tag, L in (("case no-Y: X u Z", sorted(set(LX) | set(LZ))), ("case no-X: Y u Z", sorted(set(LY) | set(LZ)))):
                a, sup = s_value(L); b = s_value_elem(L)
                say("  %s: s=%s (%.4f) elem=%s agree=%s best supports=%s" % (tag, a, float(a), b, a == b, [sorted(x) for x in sup]))
    open(HERE + "hard_%s.out" % path.split("/")[-1].split(".")[0], "w").write("\n".join(out) + "\n")
