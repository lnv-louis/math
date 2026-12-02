# Round 2. Prop 6.3** (7'-heads version of Menon 6.3, Sun-free) : exact constants and two checks.
# (1) D = emptyset when every head is 7': brute force over random antichains of 7'-vectors.
# (2) The explicit linear combination giving z7 + z8 >= 31/224 - bA/6 - bB/7 (lambda = 1).
# (3) Independent check of (2): vertex enumeration of the LP
#       min z7 + z8  s.t. (a) r7 + 7 z7 >= 1 - bA, (b) r8 + 8 z8 >= 1 - bB,
#       (c) r7 + r8 + z7 + z8 <= 35/32, (d) r7 + z7 <= 5/8, all vars >= 0,
#     on a grid of (bA, bB), compared with max(0, 31/224 - bA/6 - bB/7) where that combination is tight.
import itertools, random
from fractions import Fraction as Fr

EPS = Fr(1, 729) + Fr(1, 15625)
W35 = Fr(6, 7) * Fr(35, 8) * EPS            # = (15/4) eps
ONE_M2 = Fr(35, 32) - Fr(31, 224) + W35
M2 = 1 - ONE_M2
M_MENON = Fr(7727329, 583200000)
print("1 - m2 =", ONE_M2, "=", float(ONE_M2))
print("m2     =", M2, "=", float(M2), " (Menon m =", float(M_MENON), ")")
assert W35 == Fr(15, 4) * EPS
assert Fr(35, 32) + Fr(35, 8) * EPS - Fr(29, 256) == 1 - M_MENON

# (1) D empty for 7'-heads. Vectors over (2,3,5,7); heads have 7-exponent 0.
def ge(a, b): return all(x >= y for x, y in zip(a, b))
def add(a, b): return tuple(x + y for x, y in zip(a, b))
AL, BE = (0, 0, 0, 1), (3, 0, 0, 0)
random.seed(7)
bad = 0; ntest = 0
for _ in range(3000):
    pts = {(random.randint(0, 4), random.randint(0, 3), random.randint(0, 2), 0) for _ in range(random.randint(1, 5))}
    H = [p for p in pts if not any(q != p and ge(p, q) for q in pts)]
    # enumerate the box and test D membership
    for x in itertools.product(range(9), range(5), range(4), range(3)):
        inA = any(ge(x, add(h, AL)) for h in H)
        inB = any(ge(x, add(h, BE)) for h in H)
        inAB = any(ge(x, add(add(h, AL), BE)) for h in H)
        ntest += 1
        if inA and inB and not inAB: bad += 1
print(f"D-membership tests: {ntest}, points of D found: {bad}")
assert bad == 0

# (2) explicit combination, symbolic in (bA, bB): z7 + z8 = (1/7)(6 z7 + 7 z8) + (1/7) z7
#   (a)+(b)+(c): 6 z7 + 7 z8 >= 29/32 - bA - bB ;  (a)+(d): 6 z7 >= 3/8 - bA
def comb(bA, bB):
    return Fr(1, 7) * (Fr(29, 32) - bA - bB) + Fr(1, 42) * (Fr(3, 8) - bA)
for bA in [Fr(0), Fr(1, 100), Fr(1, 37)]:
    for bB in [Fr(0), Fr(1, 50)]:
        assert comb(bA, bB) == Fr(31, 224) - bA / 6 - bB / 7

# (3) LP by vertex enumeration (variables r7, r8, z7, z8)
def solve(M, v):
    n = len(M); M = [row[:] + [v[i]] for i, row in enumerate(M)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return None
        M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]

def lp_min(bA, bB):
    # constraints as  g . x >= h
    G = [([1, 0, 7, 0], 1 - bA), ([0, 1, 0, 8], 1 - bB), ([-1, -1, -1, -1], -Fr(35, 32)),
         ([-1, 0, -1, 0], -Fr(5, 8))] + [([1 if j == i else 0 for j in range(4)], 0) for i in range(4)]
    best = None
    for S in itertools.combinations(range(len(G)), 4):
        x = solve([[Fr(a) for a in G[i][0]] for i in S], [Fr(G[i][1]) for i in S])
        if x is None: continue
        if all(sum(Fr(a) * b for a, b in zip(g, x)) >= h for g, h in G):
            val = x[2] + x[3]
            if best is None or val < best: best = val
    return best

for bA in [Fr(k, 300) for k in range(0, 7)]:
    for bB in [Fr(k, 300) for k in range(0, 7)]:
        v = lp_min(bA, bB)
        assert v is not None and v >= Fr(31, 224) - bA / 6 - bB / 7, (bA, bB, v)
print("LP min z7+z8 at bA=bB=0:", lp_min(Fr(0), Fr(0)), "(expected 31/224 =", Fr(31, 224), ")")
assert lp_min(Fr(0), Fr(0)) == Fr(31, 224)
# contradiction for b = 0: nu >= lambda and nu + z7 + z8 <= 35/32 + W35
print("margin (35/32 + W35 - 1) - 31/224 =", Fr(35, 32) + W35 - 1 - Fr(31, 224), "(must be < 0)")
assert Fr(35, 32) + W35 - 1 - Fr(31, 224) == -M2 and M2 > 0
print("OK")
