"""Independent checker for order 192: rebuilds each group from GAP-exported permutations and
checks that each word is a Hamiltonian cycle of Cay(G, S u S^-1), for every listed set S.
Streams the word files, so the 1.3 GB file is never held in memory. Stdlib only.
usage: python3 -B check192.py perm.txt[.gz] sets.txt[.gz] words... ('-' reads words from stdin)
Fails on: a letter outside S u S^-1, a repeated or missed vertex, a word that does not close,
a word for an unlisted set, a duplicate word, or a listed set with no word."""
import gzip, sys

def op(fn):
    if fn == '-': return sys.stdin
    return gzip.open(fn, 'rt') if fn.endswith('.gz') else open(fn)

def read_perms(fn):
    P = {}; it = iter(op(fn))
    for line in it:
        _, gid, n, deg = line.split(); n = int(n)
        P[int(gid)] = [tuple(map(int, next(it).split())) for _ in range(n)]
    return P

def read_sets(fn):
    out = {}; g = None
    for line in op(fn):
        if line.startswith('G'): g = int(line.split()[1]); out[g] = set()
        elif line.startswith('S'): out[g].add(tuple(map(int, line.split()[1:])))
    return out

class Group:
    """Right multiplication by s, column by column: x*y means apply x, then y (GAP convention)."""
    def __init__(self, perms):
        self.p = perms; self.n = len(perms); self.idx = {q: i for i, q in enumerate(perms)}
        deg = len(perms[0])
        assert len(self.idx) == self.n, 'perms not distinct'
        assert perms[0] == tuple(range(deg)), 'index 0 is not the identity'
        self.col = {}; self.inv = {}
    def right(self, s):
        c = self.col.get(s)
        if c is None:
            ps = self.p[s]; idx = self.idx
            c = self.col[s] = [idx[tuple(map(ps.__getitem__, q))] for q in self.p]
        return c
    def inverse(self, s):
        if s not in self.inv:
            q = self.p[s]; r = [0] * len(q)
            for i, j in enumerate(q): r[j] = i
            self.inv[s] = self.idx[tuple(r)]
        return self.inv[s]

def main(argv):
    P = read_perms(argv[0]); sets = read_sets(argv[1])
    assert set(P) == set(sets), 'perm and set group ids differ'
    done = {g: set() for g in sets}
    ok = bad = dup = unlisted = 0; cache = {}
    for fn in argv[2:]:
        for line in op(fn):
            if not line.startswith('W'): continue
            a, b = line.split('|'); h = a.split()
            g = int(h[1]); S = tuple(map(int, h[3:]))
            if g not in sets or S not in sets[g]: unlisted += 1; print('UNLISTED', g, S); continue
            if S in done[g]: dup += 1; print('DUPLICATE', g, S); continue
            done[g].add(S)
            G = cache.get(g)
            if G is None: cache.clear(); G = cache[g] = Group(P[g])
            w = list(map(int, b.split())); n = G.n
            D = set(S) | {G.inverse(s) for s in S}
            good = len(w) == n and set(w) <= D
            if good:
                cols = {s: G.right(s) for s in D}
                v = 0; path = []
                for s in w:
                    v = cols[s][v]; path.append(v)
                good = v == 0 and len(set(path)) == n
            if good: ok += 1
            else: bad += 1; print('FAIL', g, S)
    missing = sum(len(sets[g]) - len(done[g]) for g in sets)
    for g in sorted(sets):
        for S in sorted(sets[g] - done[g])[:3]: print('MISSING', g, S)
    nsets = sum(len(v) for v in sets.values())
    print(f'groups {len(sets)} sets {nsets} ok {ok} bad {bad} duplicates {dup} unlisted {unlisted} missing {missing}')
    return 1 if bad or dup or unlisted or missing else 0

sys.exit(main(sys.argv[1:]))
