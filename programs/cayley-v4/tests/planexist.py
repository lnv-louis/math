# Abstract plan-existence search for the level-chain construction.
# V = F2^d (P/Phi(P), assumed elementary so m_j even iff new vector not in span),
# beta: alternating bilinear V x V -> W = F2^2 (W elements as ints 0..3).
import itertools, random, sys

def span(vecs):
    sp = {0}
    for v in vecs:
        sp |= {x ^ v for x in sp}
    return sp

def make_beta(d, vals):
    # vals[(i,j)] for i<j basis pairs
    def beta(u, v):
        r = 0
        for (i, j), w in vals.items():
            if ((u >> i) & 1) and ((v >> j) & 1): r ^= w
            if ((u >> j) & 1) and ((v >> i) & 1): r ^= w
        return r
    return beta

def plan_exists(S, beta):
    n = len(S)
    for z in (1, 2, 3):
        good = lambda x: x == 0 or x == z
        for a, b in itertools.permutations(range(n), 2):
            if good(beta(S[a], S[b])): continue
            rest = [i for i in range(n) if i not in (a, b)]
            for perm in itertools.permutations(rest):
                ok = True; reach = {0}; placed = [a, b]
                for s in perm:
                    T = {0 if beta(S[s], S[t]) == 0 else 1 for t in placed if good(beta(S[s], S[t]))}
                    if not T: ok = False; break
                    even = S[s] not in span([S[t] for t in placed])
                    new = set()
                    for v in reach:
                        if T == {0, 1}: new |= {0, 1}
                        elif T == {1}: new.add(1 if even else v)
                        else: new.add(0 if even else v)
                    reach = new; placed.append(s)
                if ok and 1 in reach: return (z, a, b, perm)
    return None

def valid(S, beta, d):
    if span(S) != set(range(2 ** d)): return False
    if any(s == 0 for s in S): return False
    img = span([beta(x, y) for x in S for y in S])
    if img != {0, 1, 2, 3}: return False
    for s in S:   # no central element
        if all(beta(s, t) == 0 for t in S): return False
    return True

if __name__ == "__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    cnt = 0; bad = []
    for d in (3, 4):
        pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
        for trial in range(4000 if d == 3 else 3000):
            vals = {p: random.randrange(4) for p in pairs}
            beta = make_beta(d, vals)
            k = random.randint(3, 6)
            S = [random.randrange(1, 2 ** d) for _ in range(k)]
            if not valid(S, beta, d): continue
            cnt += 1
            if plan_exists(S, beta) is None:
                bad.append((d, vals, S))
    print("checked", cnt, "no-plan", len(bad))
    for x in bad[:10]: print(x)
