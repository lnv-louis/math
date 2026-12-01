# Independent replay of Hamiltonian cycle words.
# usage: python3 -B replay.py perm.txt[.gz] sets.txt[.gz] words.txt[.gz]
import gzip, sys

def op(fn):
    return gzip.open(fn, 'rt') if fn.endswith('.gz') else open(fn)

def load_perms(fn):
    G = {}
    cur = None
    for line in op(fn):
        t = line.split()
        if t[0] == 'G':
            cur = int(t[1]); n = int(t[2]); G[cur] = []
        else:
            G[cur].append(tuple(map(int, t)))
    return G

def table(perms):
    idx = {p: k for k, p in enumerate(perms)}
    n = len(perms)
    assert len(idx) == n, "perms not distinct"
    deg = len(perms[0])
    assert perms[0] == tuple(range(deg)), "index 0 not identity"
    # mul[a][b] = index of a*b with GAP convention: x^(a*b) = (x^a)^b
    mul = [[idx[tuple(perms[b][perms[a][x]] for x in range(deg))] for b in range(n)] for a in range(n)]
    inv = [row.index(0) for row in mul]
    return mul, inv

def load_sets(fn):
    S = {}
    cur = None
    for line in op(fn):
        t = line.split()
        if t[0] == 'G':
            cur = int(t[1]); S[cur] = []
        elif t[0] == 'S':
            S[cur].append(tuple(map(int, t[1:])))
    return S

def main():
    P = load_perms(sys.argv[1]); S = load_sets(sys.argv[2])
    seen = {g: set() for g in S}
    gid = {}; c = 0
    for g in S:
        for t in S[g]:
            c += 1; gid[(g, t)] = c
    assert set(P) == set(S), 'perm/sets group ids differ'
    nok = nbad = 0
    tabs = {}
    for line in op(sys.argv[3]):
        head, word = line.split('|')
        h = head.split(); g = int(h[1]); si = int(h[2]); gens = tuple(map(int, h[3:]))
        word = list(map(int, word.split()))
        if g not in tabs: tabs[g] = table(P[g])
        mul, inv = tabs[g]
        n = len(mul)
        err = None
        if gens not in S[g]: err = "gens not a listed set of group"
        elif gens in seen[g]: err = "duplicate set"
        elif len(word) != n: err = "length %d" % len(word)
        else:
            allowed = set(gens) | {inv[s] for s in gens}
            v = 0; vis = {0}
            for k, s in enumerate(word):
                if s not in allowed: err = "step %d letter %d not in S u S^-1" % (k, s); break
                v = mul[v][s]
                if k < n - 1:
                    if v in vis: err = "repeat at step %d" % k; break
                    vis.add(v)
            if err is None and v != 0: err = "does not close"
            if err is None and len(vis) != n: err = "not all vertices"
        if gid.get(gens and (g,gens)) != si: print('NOTE index field', g, si, 'listed as', gid.get((g,gens)))
        seen[g].add(gens)
        if err: nbad += 1; print("FAIL", g, si, err)
        else: nok += 1
    missing = sum(len(S[g]) - len(seen[g]) for g in S)
    print("groups", len(S), "sets", sum(len(v) for v in S.values()), "ok", nok, "bad", nbad, "missing", missing)
    sys.exit(1 if nbad or missing else 0)

main()
