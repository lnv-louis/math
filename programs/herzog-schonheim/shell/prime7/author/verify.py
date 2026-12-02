# Independent cross-check of the weight side of fincrit2.py (FC7'), using exponent vectors and
# brute-force densities (count multiples in [0, L)), not inclusion-exclusion and not divisibility tests.
# For every antichain H of the given index list and all A, B subsets of H, recompute
#   W(T), D-membership, Z7out, Z8out, UB78 = W(T) - w(Z7out) - w(Z8out)
# and compare with fincrit2.check (the S35 term is checked against Menon's bound (6/7) eps W(U)).
import itertools, sys
from fractions import Fraction
from math import gcd
import fincrit as fc
import fincrit2 as f2

P = (2, 3, 5, 7)
def vec(n):
    v = []
    for p in P:
        k = 0
        while n % p == 0: n //= p; k += 1
        v.append(k)
    assert n == 1
    return tuple(v)
def ge(a, b): return all(x >= y for x, y in zip(a, b))
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def brute_dens(S):
    L = 1
    for s in S: L = fc.lcm(L, s)
    assert L <= 5 * 10**6
    return Fraction(sum(1 for n in range(L) if any(n % s == 0 for s in S)), L)

PI = Fraction(35, 8)
ALPHA, BETA = vec(7), vec(8)
EPS = Fraction(1, 729) + Fraction(1, 15625)

def check_list(name, inds):
    n = bad = 0
    for H in [(1,)] + fc.antichains(inds):
        Hv = [vec(h) for h in H]
        inU = lambda x: any(ge(x, h) for h in Hv)
        inUa = lambda x: any(ge(x, add(h, ALPHA)) for h in Hv)
        inUb = lambda x: any(ge(x, add(h, BETA)) for h in Hv)
        inUab = lambda x: any(ge(x, add(add(h, ALPHA), BETA)) for h in Hv)
        inD = lambda x: inUa(x) and inUb(x) and not inUab(x)
        WT = PI*brute_dens([7*h for h in H] + [8*h for h in H])
        subsets = [()] + [C for k in range(1, len(H)+1) for C in itertools.combinations(H, k)]
        for A in subsets:
            for B in subsets:
                n += 1
                Z7 = [add(vec(h), ALPHA) for h in H if h not in A]
                Z8 = [add(vec(h), BETA) for h in H if h not in B]
                w = lambda x: Fraction(1, 2**x[0] * 3**x[1] * 5**x[2] * 7**x[3])
                assert not set(Z7) & set(Z8) or all(inD(z) for z in set(Z7) & set(Z8))  # Lemma 6.2(2)
                UB78 = WT - sum(w(z) for z in Z7 if not inD(z)) - sum(w(z) for z in Z8 if not inD(z))
                mu = {S: 0 for S in subsets}   # mu is irrelevant for UB78; pass dummy values
                mu[H] = 1
                ok, LB, UB, ab, UB78c = f2.check(H, A, B, {**mu, (): 0}, 1, 1)
                WU = PI*brute_dens(list(H))
                if UB78c != UB78 or not (UB - UB78 <= Fraction(6, 7)*EPS*WU + 1/Fraction(10**9) + sum(w(z) for z in Z8 if not inD(z))):
                    bad += 1
                    print("MISMATCH", name, H, A, B, UB78, UB78c)
    print(f"{name}: cases={n} mismatches={bad}")

IND = {"A5": [5, 6, 10, 12, 15, 20, 30, 60],
       "S5": [2, 5, 6, 10, 12, 15, 20, 24, 30, 40, 60, 120],
       "A5xC3": [3, 5, 6, 10, 12, 15, 18, 20, 30, 36, 45, 60, 90, 180]}
for nm in sys.argv[1:] or IND:
    check_list(nm, IND[nm])
