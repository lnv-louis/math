# Exact numbers for Theorem C1 (G = F * F_7, so Q = G/F_7 is A5, SL(2,5) or A6) and Prop 6.3*.
# s(F): max sum 1/lam over pairwise non-coprime sets of proper subgroup indices (capacity bound
#       for the universal parts: nu >= 1 - s(F)).
# D(F): max density of an antichain of proper indices; every proper index is a multiple of an
#       element of M(F), so D(F) <= dens(M(F)).
# count: nu <= c7*Pi*dens(H) (Menon Prop 5.1 count, Sun-free). Contradiction iff 1 - s(F) > c7*Pi*D(F).
import itertools
from fractions import Fraction
from math import gcd

def lcm(a, b): return a*b//gcd(a, b)
def dens(S):
    tot = Fraction(0)
    for k in range(1, len(S)+1):
        for C in itertools.combinations(S, k):
            L = 1
            for x in C: L = lcm(L, x)
            tot += Fraction((-1)**(k+1), L)
    return tot

IND = {  # SHELL.md section 7 (GAP)
 "A5": [5, 6, 10, 12, 15, 20, 30, 60],
 "SL(2,5)": [5, 6, 10, 12, 15, 20, 24, 30, 40, 60, 120],
 "A6": [6, 10, 15, 20, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360],
}
EPS = Fraction(1, 729) + Fraction(1, 15625)
C7 = Fraction(1, 7) + Fraction(6, 7)*(Fraction(1, 8) + EPS)
PI = Fraction(35, 8)
M = Fraction(29, 256) - Fraction(3, 32) - PI*EPS
print("c7*Pi =", C7*PI, "=", float(C7*PI))
print("Menon margin m =", M, "=", float(M), "; 1-m =", float(1-M))

def s_of(ind):
    best = Fraction(0)
    for k in range(1, len(ind)+1):
        for S in itertools.combinations(ind, k):
            if all(gcd(a, b) > 1 for a, b in itertools.combinations(S, 2)):
                best = max(best, sum(Fraction(1, x) for x in S))
    return best

def maxdens(ind):
    best, arg = Fraction(0), None
    for k in range(1, len(ind)+1):
        for S in itertools.combinations(ind, k):
            if all(a % b and b % a for a, b in itertools.combinations(S, 2)):
                d = dens(S)
                if d > best: best, arg = d, S
    return best, arg

for F, ind in IND.items():
    s = s_of(ind); D, arg = maxdens(ind)
    lhs, rhs = 1 - s, C7*PI*D
    print(f"{F}: s={s} cap=1-s={lhs} ({float(lhs):.4f}); D={D} at {arg}; c7*Pi*D={float(rhs):.4f}; "
          f"{'PASS' if lhs > rhs else 'FAIL'} (margin {float(lhs-rhs):.4f})")

# Prop 6.3* identity check: Menon's final inequality rearranges to nu <= (1-m)*lambda + (bA+bB)/8.
# Steps (as linear forms in lambda, z7, z8, W(D), z7out, z8out, rho7, rho8, nu, bA, bB):
# (11') lam <= rho7 + bA + 7 z7 ; lam <= rho8 + bB + 8 z8
# (12)  rho7 + rho8 + z7out <= (35/32) lam - W(D)
# (14') W(D) + z7out + z8out <= (35/32 + 35 eps/8) lam - nu
# (6.2) (3/4) z7 + z8 <= z7out + z8out + W(D) ; z7 <= W(D) + z7out
lam = Fraction(1)
coef = Fraction(35, 32) + PI*EPS - Fraction(29, 256)
print("nu <= coef*lambda + (bA+bB)/8 with coef =", coef, "; 1-m =", 1-M, "; equal:", coef == 1-M)
