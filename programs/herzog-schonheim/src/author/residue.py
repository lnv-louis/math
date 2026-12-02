"""Residue check for orders whose refined profiles survive (G^(oo) = F, r = |G/F|).
Each index d is universal (F <= H, d | r) or non-universal (d = h*l, h | r, l > 1 an index of F).
Necessary conditions tested for each assignment:
  t := r * sum_{nonuniv} 1/d is an integer with 1 <= t <= r     (non-universal parts fill t F-cosets)
  t >= r * dens(U_{nonuniv} h Z)                                  (Sun's bound in solvable G/F)
  sum_{nonuniv} r/h >= m * t, m = ceil(1/max(1/l))                (each fibre needs >= 1/(1/l_max) pieces)
Usage: python3 -B residue.py n F_order F_id
"""
import sys
from fractions import Fraction
from math import lcm, ceil
from itertools import combinations
from perfect_idx import IDX
from refine import search


def dens(hs):
    hs = sorted(set(hs))
    L = 1
    for h in hs:
        L = lcm(L, h)
    return Fraction(sum(1 for x in range(L) if any(x % h == 0 for h in hs)), L)


def check(D, r, idx):
    """Enumerate the universal set first (subset of D dividing r), then decompositions of the rest,
    pruning on Sun's density bound (density only grows as h's are added)."""
    lmin = min(l for l in idx if l > 1)
    divr = [d for d in D if r % d == 0]
    good = []
    for k in range(len(divr) + 1):
        for Us in combinations(divr, k):
            J = [d for d in D if d not in Us]
            if not J:
                continue
            t = r * sum(Fraction(1, d) for d in J)
            if t.denominator != 1 or not (1 <= t <= r):
                continue
            opts = []
            for d in J:
                o = sorted({d // l for l in idx if l > 1 and d % l == 0 and r % (d // l) == 0}, reverse=True)
                if not o:
                    break
                opts.append(o)
            else:
                def rec(i, hs):
                    if i == len(J):
                        if sum(Fraction(r, h) for h in hs) >= lmin * t:
                            good.append((int(t), Us, tuple(zip(J, hs))))
                        return
                    for h in opts[i]:
                        if r * dens(hs + [h]) <= t:
                            rec(i + 1, hs + [h])
                            if len(good) > 50:
                                return
                rec(0, [])
    return good


if __name__ == "__main__":
    n, m, i = map(int, sys.argv[1:4])
    r = n // m
    idx = IDX[(m, i)]
    A = {h * l for h in range(1, r + 1) if r % h == 0 for l in idx if h * l >= 3}
    profs = search(A)
    tot = 0
    for D in profs:
        g = check(D, r, idx)
        tot += len(g)
        if g:
            print("SURVIVES", D, "assignments:", len(g), "example t,J:", g[0])
    print(n, (m, i), "profiles", len(profs), "surviving assignments", tot)
