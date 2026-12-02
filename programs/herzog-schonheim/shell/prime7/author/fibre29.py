# Round 2. Sharpening of the fibre-type LP at the binding type (x = 29, A- and B-deficit, Pi_C = 5/4).
# A fibre with |T∩y| = 29 has s_U(y) = 31/60 only if A5 \ (T∩y) is tiled by one coset of each index
# 6, 10, 12, 15, 20, 30, 60 (sizes 10+6+5+4+3+2+1 = 31; no other pairwise non-coprime index set
# has size sum 31). Enumerate all such tilings Y and test whether T0 = A5 \ Y contains two disjoint
# minimal realizations of bad triples (needed for an A-deficit and a B-deficit in the same fibre).
# Also prints every bound on mu of the fibre-type LP, sorted, with the sharpened x = 29 value.
import itertools
from fractions import Fraction as Fr
import fincrit as fc
import fibretypes as ft   # reuses the A5 coset lists (runs the LP printout once more)

L, pc = ft.L, ft.pc
IDX = [6, 10, 12, 15, 20, 30, 60]
assert sum(60 // a for a in IDX) == 31
sums31 = [s for k in range(len(ft.inds) + 1) for s in itertools.combinations(ft.inds, k)
          if all(fc.gcd(p, q) > 1 for p, q in itertools.combinations(s, 2)) and sum(60 // a for a in s) == 31]
print("pairwise non-coprime index sets with size sum 31:", sums31)

BADR = set()
for S, sz in ft.BAD.items(): BADR |= ft.realizations(S, sz)
BADR = sorted(BADR)
print("bad realizations (all five triples):", len(BADR))

tilings = []
def rec(i, used, chosen):
    if i == len(IDX):
        tilings.append(used); return
    for m in L[IDX[i]]:
        if not (m & used): rec(i + 1, used | m, chosen + [m])
rec(0, 0, [])
full = (1 << 60) - 1
print("tilings of a 31-point set by one coset of each of", IDX, ":", len(tilings))
nAB = 0
for Y in tilings:
    T0 = full & ~Y
    inside = [b for b in BADR if (b & T0) == b]
    if any(not (a & b) for a, b in itertools.combinations(inside, 2)): nAB += 1
print("of these, complements containing two disjoint bad realizations:", nAB)
