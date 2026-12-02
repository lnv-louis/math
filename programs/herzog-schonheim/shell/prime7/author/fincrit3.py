# Round 2: criterion FC7'' = FC7' (fincrit2.py) plus two new exclusions.
#   R7   (Lemma R7):  rho7 <= W(up 7H) - w(Z7) = (5/8) dens(H) - w(Z7)   [heads are 7', so D is empty]
#                     contradiction if mu(A)/r > (5/8) dens(H) - w(Z7).
#   AB   (Lemma ABG): eta in A, eta' in B must have gcd > 1 (Omega7, Omega8 disjoint; F1 in Q);
#                     (H, A, B) violating this cannot occur.
# A case (H, A, B) passes if AB excludes it, or FC7' closes it, or R7 closes it.
# Usage: python3 -B fincrit3.py A5 SL25 S5 A5xC2 A5xC3 A5xC4 A5xV4 ...
import sys, itertools
from fractions import Fraction as Fr
from math import gcd
import fincrit2 as f2

stats = {}
orig = f2.check
def check3(H, A, B, mu, r, packv):
    ok, LB, UB, ab, UB78 = orig(H, A, B, mu, r, packv)
    if any(gcd(a, b) == 1 for a in A for b in B):
        stats["AB"] = stats.get("AB", 0) + 1
        return True, Fr(1), Fr(0), ab, UB78          # excluded configuration (gap reported as 1)
    Z7 = [7 * h for h in H if h not in A]
    R7 = Fr(5, 8) * f2.dens(H) - sum(Fr(1, z) for z in Z7)
    muA = mu[tuple(A)] if A else 0
    gaps = {"FC7'": max(LB - UB, ab - UB78), "R7": Fr(muA, r) - R7}
    key = max(gaps, key=gaps.get); best = gaps[key]
    if best > 0 and (packv != r or key == "R7" or ok):   # count final verdicts once
        stats[key] = stats.get(key, 0) + 1
    # report the best gap among all checks as LB - UB (fincrit2 prints min over cases)
    return best > 0, best, Fr(0), ab, UB78
f2.check = check3

if __name__ == "__main__":
    args = sys.argv[1:]
    f2.CRUDE35 = "-c35" in args
    for nm in [a for a in args if not a.startswith("-")]:
        stats.clear()
        f2.run(nm, "-v" in args)
        print("  closed by new checks (after packing):", stats)
