"""Fibre test (referee). F = G^(oo), r = [G:F]. Parts: universal (F <= H, d | r) or (h, l), d = h*l, h | r, l > 1 in Idx(F).
Necessary: (A) U := sum_univ r/d, t := r - U = r*sum_J 1/d >= 1 integer;
(B) every non-universal image has r/h cosets inside the t non-universal cosets, and by Sun in solvable G/F
    t >= #{x in Z_r : h_i | x for some i in J};  (C) pieces: sum_J r/h_i >= lmin * t.
Reports all assignments passing (A),(B) [and separately (C)]. Usage: python3 -B vresidue.py n m i [noSun]"""
import sys
from fractions import Fraction
from itertools import combinations
from perf_idx import IDX  # GAP output (perf.g), next to this file
n, m, i = map(int, sys.argv[1:4]); noSun = len(sys.argv) > 4
r = n // m; idx = IDX[(m, i)]; lmin = min(l for l in idx if l > 1)
profs = [tuple(map(int, l.split())) for l in open("refined_%d_%d_%d.txt" % (n, m, i))]
def cover(hs):
    return sum(1 for x in range(r) if any(x % h == 0 for h in hs))
total = 0; totC = 0
for D in profs:
    divr = [d for d in D if r % d == 0]
    for k in range(len(divr) + 1):
        for Us in combinations(divr, k):
            J = [d for d in D if d not in Us]
            t = r - sum(Fraction(r, d) for d in Us)
            if not J or t.denominator != 1 or t < 1: continue
            t = int(t)
            opts = []
            for d in J:
                o = [d // l for l in idx if l > 1 and d % l == 0 and r % (d // l) == 0]
                if not o: break
                opts.append(sorted(set(o)))
            else:
                def rec(j, hs):
                    global total, totC
                    if (cover(hs) if not noSun else max([r // h for h in hs] or [0])) > t: return
                    if j == len(J):
                        total += 1
                        if sum(r // h for h in hs) >= lmin * t:
                            totC += 1
                            if totC <= 3: print("SURVIVOR", D, "univ", Us, "t", t, list(zip(J, hs)))
                        return
                    for h in opts[j]: rec(j + 1, hs + [h])
                rec(0, [])
print(n, (m, i), "profiles", len(profs), "assignments passing A+B", total, "passing A+B+C", totC, "(Sun off)" if noSun else "")
