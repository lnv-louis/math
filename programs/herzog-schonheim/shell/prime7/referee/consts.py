"""Referee: exact constants for Theorem C1, Prop 6.3*, Prop 6.3**, Lemma CAP4 sums."""
from fractions import Fraction as Fr
from itertools import combinations
from math import gcd, lcm
import sys

eps = Fr(1, 729) + Fr(1, 15625)
Pi = Fr(35, 8)
c7 = Fr(1, 7) + Fr(6, 7) * (Fr(1, 8) + eps)
c7Pi = c7 * Pi
print("c7*Pi =", c7Pi, float(c7Pi), "author 26708957/24300000:", c7Pi == Fr(26708957, 24300000))
m = Fr(29, 256) - Fr(3, 32) - Pi * eps
print("Menon m =", m, float(m), "== 7727329/583200000:", m == Fr(7727329, 583200000))
print("35/32+35eps/8-29/256 == 1-m:", Fr(35, 32) + 35 * eps / 8 - Fr(29, 256) == 1 - m)
one_m2 = Fr(35, 32) - Fr(31, 224) + Fr(15, 4) * eps
m2 = 1 - one_m2
print("1-m2 =", one_m2, "== 81711037/85050000:", one_m2 == Fr(81711037, 85050000),
      "== 107/112+15eps/4:", one_m2 == Fr(107, 112) + Fr(15, 4) * eps)
print("m2 =", m2, float(m2), "== 3338963/85050000:", m2 == Fr(3338963, 85050000))
# layer-0 weight of (U+6e3)u(U+6e5) per unit lambda
print("(6/7)*eps*Pi == 15eps/4:", Fr(6, 7) * eps * Pi == Fr(15, 4) * eps)
# Prop 6.3** derivation: z7+z8 >= (1/7)(29/32) + (1/42)(3/8)
print("31/224 check:", Fr(1, 7) * Fr(29, 32) + Fr(1, 42) * Fr(3, 8) == Fr(31, 224))
print("Pi/7 == 5/8:", Pi / 7 == Fr(5, 8), " W(T)/lambda = Pi*(1/7+1/8-1/56) =", Pi * (Fr(1, 7) + Fr(1, 8) - Fr(1, 56)))

# small LP check of Prop 6.3** by vertex enumeration at beta = 0 (lambda = 1):
# minimise z7+z8 s.t. 1<=r7+7z7, 1<=r8+8z8, r7+r8<=35/32-z7-z8, r7+z7<=5/8, all >= 0
# brute force over a fine rational grid is not exact; instead solve 2-var reduction:
# for fixed z7,z8 feasibility needs r7 in [1-7z7, 5/8-z7], r8 >= 1-8z8, r7+r8 <= 35/32 - z7 - z8.
def feasible(z7, z8):
    lo7 = max(Fr(0), 1 - 7 * z7); hi7 = Fr(5, 8) - z7
    lo8 = max(Fr(0), 1 - 8 * z8)
    return lo7 <= hi7 and lo7 + lo8 <= Fr(35, 32) - z7 - z8
best = None
N = 448
for a in range(0, N + 1):
    for b in range(0, N + 1):
        z7, z8 = Fr(a, 8 * N), Fr(b, 8 * N)
        if feasible(z7, z8) and (best is None or z7 + z8 < best): best = z7 + z8
print("grid LP min z7+z8 (beta=0) =", best, " 31/224:", best == Fr(31, 224), "attained at (1/16,17/224):", feasible(Fr(1, 16), Fr(17, 224)))

# s(F) and density of minimal indices, from GAP index sets
def indices(fn):
    idx = set()
    with open(fn) as f:
        for line in f:
            p = line.split()
            if p[0] == "S": idx.add(int(p[3]))
            if p[0] == "C": idx.add(int(p[3]))
    return sorted(idx)
def s_max(proper):
    best = Fr(0); bestset = None
    n = len(proper)
    for k in range(1, n + 1):
        for c in combinations(proper, k):
            if all(gcd(x, y) > 1 for x, y in combinations(c, 2)):
                v = sum(Fr(1, x) for x in c)
                if v > best: best, bestset = v, c
    return best, bestset
def dens(S):
    S = [x for x in S if not any(y != x and x % y == 0 for y in S)]
    tot = Fr(0)
    for k in range(1, len(S) + 1):
        for c in combinations(S, k):
            tot += (-1) ** (k + 1) * Fr(1, lcm(*c))
    return tot
import os
D = os.path.dirname(os.path.abspath(__file__)) + "/"
for name in ["A5", "SL25", "A6"]:
    idx = indices(D + name + ".dat")
    proper = [x for x in idx if x > 1]
    mins = [x for x in proper if not any(y != x and x % y == 0 for y in proper)]
    s, ss = s_max(proper)
    lam = dens(mins)
    ub = c7Pi * lam
    print(name, "proper indices", proper, "minimal", mins, "dens(min) =", lam,
          "s =", s, "1-s =", 1 - s, float(1 - s), "c7Pi*lam =", float(ub), "margin =", 1 - s - ub, float(1 - s - ub))

# Lemma CAP4 sums
others = [6, 10, 12, 15, 20, 24, 30, 40, 48, 60, 80, 120]
print("CAP4 step2 sum*240 =", 240 * sum(Fr(1, h) for h in others))
rem = [12, 20, 24, 30, 40, 48, 60, 80, 120]
print("CAP4 step4 sum*240 =", 240 * sum(Fr(1, h) for h in rem))
