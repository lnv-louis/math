# Round 2 probe: does adding (ab) lambda <= rho7 + rho8 + beta_AB + sum_{eta not in A∪B} 1/eta
# improve Prop 6.3**? Exact LP by vertex enumeration (lambda = 1).
# vars x = (r7, r8, y0, yA, yB, yAB); z7 = (y0+yB)/7, z8 = (y0+yA)/8; minimise Z = z7 + z8.
import itertools, sys
from fractions import Fraction as Fr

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

Z = [0, 0, Fr(1, 7) + Fr(1, 8), Fr(1, 8), Fr(1, 7), 0]
def cons(bA, bB, bAB, use_ab, use_d):
    C = [([1, 0, 1, 0, 1, 0], 1 - bA),                      # (a)
         ([0, 1, 1, 1, 0, 0], 1 - bB),                      # (b)
         ([-1, -1] + [-z for z in Z[2:]], -Fr(35, 32)),     # (c)
         ([0, 0, 1, 1, 1, 1], 1)]                           # (u)
    if use_d: C.append(([-1, 0, -Fr(1, 7), 0, -Fr(1, 7), 0], -Fr(5, 8)))   # (d) = R7
    if use_ab: C.append(([1, 1, 1, 0, 0, 0], 1 - bAB))    # (ab)
    C += [([1 if j == i else 0 for j in range(6)], 0) for i in range(6)]
    return C

def lpmin(C):
    best = None
    for S in itertools.combinations(range(len(C)), 6):
        x = solve([[Fr(a) for a in C[i][0]] for i in S], [Fr(C[i][1]) for i in S])
        if x is None: continue
        if all(sum(Fr(a) * b for a, b in zip(g, x)) >= h for g, h in C):
            val = sum(Fr(a) * b for a, b in zip(Z, x))
            if best is None or val < best[0]: best = (val, x)
    return best

W35 = Fr(15, 4) * (Fr(1, 729) + Fr(1, 15625))
for use_d, use_ab in [(0, 0), (1, 0), (0, 1), (1, 1)]:
    v, x = lpmin(cons(0, 0, 0, use_ab, use_d))
    print(f"R7={use_d} (ab)={use_ab}: min z7+z8 = {v} = {float(v):.5f}; margin m = {float(v - Fr(3, 32) - W35):.5f}")
# slopes in beta (with R7 and (ab)): finite differences
h = Fr(1, 1000)
v0 = lpmin(cons(0, 0, 0, 1, 1))[0]
for nm, args in [("bA", (h, 0, 0)), ("bB", (0, h, 0)), ("bAB", (0, 0, h))]:
    v1 = lpmin(cons(*args, 1, 1))[0]
    print(f"d(min Z)/d{nm} = {float((v1 - v0) / h):.5f}")
