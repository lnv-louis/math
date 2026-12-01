"""Independent checker: rebuilds each group from GAP-exported permutations (perm*.txt),
checks each word is a Hamiltonian cycle of Cay(G, S u S^-1), S generates G and is irredundant,
and every set in sets*.txt has a word. Stdlib only."""
import gzip, sys
def op(fn):
    return gzip.open(fn, 'rt') if fn.endswith('.gz') else open(fn)
def read_perms(fn):
    G = {}; it = iter(op(fn))
    for line in it:
        _, gid, n, deg = line.split(); n = int(n)
        G[int(gid)] = [tuple(map(int, next(it).split())) for _ in range(n)]
    return G
def read_sets(fn):
    out = {}; g = None
    for line in op(fn):
        if line.startswith('G'): g = int(line.split()[1]); out[g] = []
        elif line.startswith('S'): out[g].append(tuple(map(int, line.split()[1:])))
    return out
def main(N, d):
    P = read_perms(f'{d}/perm{N}.txt.gz'); sets = read_sets(f'{d}/sets{N}.txt.gz')
    words = {}; dup = 0
    for line in op(f'{d}/words{N}.txt.gz'):
        if not line.startswith('W'): continue
        a, b = line.split('|'); h = a.split()
        key = (int(h[1]), tuple(map(int, h[3:])))
        if key in words: dup += 1; print('DUPLICATE', key)
        words[key] = list(map(int, b.split()))
    ok = bad = 0
    for gid, perms in sorted(P.items()):
        n = len(perms); idx = {p: i for i, p in enumerate(perms)}
        assert len(idx) == n == N
        deg = len(perms[0]); e = tuple(range(deg)); assert perms[0] == e
        mul = lambda x, y: idx[tuple(perms[y][perms[x][k]] for k in range(deg))]  # x*y: apply x then y
        inv = [idx[tuple(sorted(range(deg), key=lambda k: p[k]))] for p in perms]
        def span(gens):
            seen = {0}; st = [0]
            while st:
                x = st.pop()
                for s in gens:
                    y = mul(x, s)
                    if y not in seen: seen.add(y); st.append(y)
            return len(seen)
        for S in sets.get(gid, []):
            w = words.get((gid, S))
            if w is None: print('MISSING', gid, S); bad += 1; continue
            D = set(S) | {inv[s] for s in S}
            good = len(w) == n and all(x in D for x in w)
            good = good and span(S) == n and all(span([t for t in S if t != s]) < n for s in S)
            cur = 0; seen = {0}
            for x in w[:-1]:
                cur = mul(cur, x)
                if cur in seen: good = False; break
                seen.add(cur)
            good = good and len(seen) == n and mul(cur, w[-1]) == 0
            if good: ok += 1
            else: bad += 1; print('FAIL', gid, S)
    listed = {(g, S) for g in sets for S in sets[g]}
    unlisted = sum(1 for k in words if k not in listed)
    print(f'order {N}: groups={len(P)} sets={len(listed)} passed={ok} failed={bad} duplicates={dup} unlisted_words={unlisted}')
    sys.exit(1 if bad or dup or unlisted else 0)
main(int(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else 'data')
