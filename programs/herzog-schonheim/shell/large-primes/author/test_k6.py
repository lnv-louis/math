# (1) Lemma K step 6: dens_{Z^2}(U_j l_jZ x h_jZ) >= dens_Z(U_j l_j h_j Z), random exact test.
# (2) Witness that Sun fails in A5: <a>, a<b>, <ab> with |a|=3, |b|=2, |ab|=5: union 7 < 60*dens{20,30,12} = 8.
import itertools, random
from fractions import Fraction
from math import gcd

def lcm(a, b): return a*b//gcd(a, b)
def incl_excl(fam, key):
    tot = Fraction(0)
    for k in range(1, len(fam)+1):
        for S in itertools.combinations(fam, k):
            tot += Fraction((-1)**(k+1), key(S))
    return tot
def lcmS(xs):
    L = 1
    for x in xs: L = lcm(L, x)
    return L

random.seed(2747)
fails, worst, N = 0, Fraction(10), 20000
vals = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 20, 21, 30, 35, 42, 60]
for _ in range(N):
    fam = [(random.choice(vals), random.choice(vals)) for _ in range(random.randint(1, 5))]
    d2 = incl_excl(fam, lambda S: lcmS([l for l, h in S]) * lcmS([h for l, h in S]))
    d1 = incl_excl(fam, lambda S: lcmS([l*h for l, h in S]))
    if d2 < d1: fails += 1
    if d1 > 0 and d2/d1 < worst: worst = d2/d1
print(f"Lemma K step 6: {N} random families, fails={fails}, min ratio dens2/dens1={worst}")

def mul(p, q): return tuple(p[q[i]] for i in range(5))
def order(p):
    e, x, k = tuple(range(5)), p, 1
    while x != e: x = mul(x, p); k += 1
    return k
def cyc(g):
    e = tuple(range(5)); S, x = {e}, g
    while x != e: S.add(x); x = mul(x, g)
    return S
def sign(p):
    s = 1
    for i in range(5):
        for j in range(i+1, 5):
            if p[i] > p[j]: s = -s
    return s
A5 = [p for p in itertools.permutations(range(5)) if sign(p) == 1]
a = (1, 2, 0, 3, 4)
b = next(x for x in A5 if order(x) == 2 and order(mul(a, x)) == 5)
U = cyc(a) | {mul(a, y) for y in cyc(b)} | cyc(mul(a, b))
d = Fraction(1, 20) + Fraction(1, 30) + Fraction(1, 12) - Fraction(1, 60)*3 + Fraction(1, 60)
print(f"A5 witness: a={a} b={b} |union|={len(U)} 60*dens={60*d} -> Sun fails: {len(U) < 60*d}")
