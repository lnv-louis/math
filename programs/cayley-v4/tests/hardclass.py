# Hard class: S pairwise non-commuting (beta(s,s') != 0), no P-essential element (no coloops).
# Check (1) full plan existence and (2) the hyperplane recipe.
import itertools, random, sys
sys.path.insert(0, '.')
from planexist import span, make_beta, plan_exists

def rank(vecs): 
    import math
    return len(span(vecs)).bit_length() - 1

def recipe(S, beta, d):
    n = len(S); full = rank(S)
    for z in (1, 2, 3):
        for Bmask in range(1, 2 ** n):
            B = [i for i in range(n) if Bmask >> i & 1]
            O = [i for i in range(n) if not Bmask >> i & 1]
            if not O or rank([S[i] for i in B]) != full - 1: continue
            if all(beta(S[a], S[b]) == z for a, b in itertools.combinations(B, 2)): continue
            if len(B) < 2: continue
            reached = set(B); grew = True
            while grew:
                grew = False
                for o in O:
                    if o not in reached and any(beta(S[o], S[r]) == z for r in reached):
                        reached.add(o); grew = True
            if all(o in reached for o in O):
                # first outer must have z-partner in B: guaranteed by BFS order (first added has partner in B)
                return (z, B)
    return None

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
cnt = 0; badp = 0; badr = 0
for trial in range(200000):
    d = random.choice((3, 4, 5))
    pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
    vals = {p: random.randrange(4) for p in pairs}
    beta = make_beta(d, vals)
    k = random.randint(4, 7)
    S = random.sample(range(1, 2 ** d), k) if k < 2 ** d else None
    if S is None: continue
    if any(beta(x, y) == 0 for x, y in itertools.combinations(S, 2)): continue
    if span(S) != set(range(2 ** d)): continue
    if any(span([t for t in S if t != s]) != set(range(2 ** d)) for s in S): continue
    if span([beta(x, y) for x in S for y in S]) != {0, 1, 2, 3}: continue
    cnt += 1
    if plan_exists(S, beta) is None: badp += 1; print("NOPLAN", d, vals, S)
    if recipe(S, beta, d) is None: badr += 1; print("NORECIPE", d, vals, S)
print("hard instances", cnt, "noplan", badp, "norecipe", badr)
