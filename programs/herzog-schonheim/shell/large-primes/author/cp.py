# Menon's constant c_p * Pi = Pi_p * (S_p + 1/(p-1)), P = primes <= p (Menon Prop 5.1, Lemma 5.2).
# Exact Fractions for 5 <= p <= 255; checks against kappa = 7/8 (Sun constant of A5, kappa.py).
from fractions import Fraction

def primes(n):
    s = [True]*(n+1); s[0] = s[1] = False
    for i in range(2, int(n**0.5)+1):
        if s[i]:
            for j in range(i*i, n+1, i): s[j] = False
    return [i for i in range(n+1) if s[i]]

def order(q, p):
    k, x = 1, q % p
    while x != 1:
        x = x*q % p; k += 1
    return k

KAPPA = Fraction(7, 8)
worst = (Fraction(0), None)
for p in primes(255):
    if p < 5: continue
    Pi = Fraction(1)
    S = Fraction(0)
    for q in primes(p-1):
        Pi *= Fraction(q, q-1)
        S += Fraction(1, q**order(q, p))
    val = Pi*(S + Fraction(1, p-1))
    if p != 7 and p != 5 and val > worst[0]: worst = (val, p)
    if p <= 31 or val > Fraction(1, 2):
        print(p, float(val), "OK" if val < KAPPA else "FAIL vs 7/8")
print("max over 11<=p<=255:", float(worst[0]), "at p =", worst[1], "< 7/8:", worst[0] < KAPPA)
# p >= 256: Menon Lemma 5.2 proves value^3 < 1/2, so value < 2^(-1/3) < 0.794 < 7/8 ((7/8)^3 = 343/512 > 1/2).
