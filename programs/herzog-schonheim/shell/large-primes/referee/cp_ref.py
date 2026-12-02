"""Referee's own computation of c_p*Pi = Pi_p*(S_p + 1/(p-1)) (Menon Prop 5.1 / Lemma 5.2).
Pi_p = prod_{q<p} q/(q-1), S_p = sum_{q<p} q^{-ord_p(q)}, sums over primes q.
 - exact Fractions for 5 <= p <= 300;
 - rigorous upper bound for 300 < p < 729 (terms with q^f > 10^40 bounded by 10^-40);
 - analytic tail for p >= 729 (T = floor(p^(1/3)) >= 9):
   Pi_p <= (35/8)*((2p+17)/17)^(1/3)        [Menon (8)]
   S_p + 1/(p-1) <= T/(p+1) + 1/(2T^2) + 1/(p-1)   [Menon (6) split at T]
   => c_p*Pi <= M(T) = (35/8)*(2/17)^(1/3)*(T+2)*(3/(2T^2) + 2/T^3), decreasing in T.
"""
from fractions import Fraction


def primes(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            for j in range(i * i, n + 1, i):
                s[j] = False
    return [i for i in range(n + 1) if s[i]]


def order(q, p):
    x, f = q % p, 1
    while x != 1:
        x = x * q % p
        f += 1
    return f


PR = primes(800)
CUT = 10 ** 40


def cpPi(p, exact=True):
    Pi = Fraction(1)
    S = Fraction(0)
    for q in PR:
        if q >= p:
            break
        Pi *= Fraction(q, q - 1)
        f = order(q, p)
        assert f >= 3 or p <= 3, (p, q, f)
        if exact or q ** f <= CUT:
            S += Fraction(1, q ** f)
        else:
            S += Fraction(1, CUT)  # upper bound
    return Pi * (S + Fraction(1, p - 1))


out = []
vals = {}
for p in PR:
    if p < 5 or p >= 729:
        continue
    v = cpPi(p, exact=(p <= 300))
    vals[p] = v
    if p <= 13:
        out.append(f"p={p} c_pPi={v} ~ {float(v):.6f}")
assert vals[5] == Fraction(421, 432)
top = sorted(((v, p) for p, v in vals.items() if p >= 11), reverse=True)[:5]
out.append("top5 (p>=11, p<729): " + ", ".join(f"p={p}:{float(v):.6f}" for v, p in top))
mx = max(v for p, v in vals.items() if 11 <= p <= 300)
out.append(f"max over 11<=p<=300 (exact) = {float(mx):.6f} at p={[p for p in vals if vals[p]==mx][0]}; < 7/8: {mx < Fraction(7, 8)}")
mx2 = max(v for p, v in vals.items() if 300 < p < 729)
out.append(f"max upper bound over 300<p<729 = {float(mx2):.6f}")
out.append(f"p=13 exact value {vals[13]} = {float(vals[13]):.10f}")
mx_all = max(v for p, v in vals.items() if 11 <= p < 729)
out.append(f"all 11<=p<729 below 0.5883: {mx_all < Fraction(5883, 10000)}; below 3/5: {mx_all < Fraction(3, 5)}")


# analytic tail
def M(T):
    c = (35 / 8) * (2 / 17) ** (1 / 3)
    return c * (T + 2) * (1.5 / T ** 2 + 2 / T ** 3)


out.append(f"tail M(9)={M(9):.5f} M(10)={M(10):.5f} M(20)={M(20):.5f}; M decreasing for T>=1 (each term (T+2)/T^k decreasing)")
out.append(f"tail bound p>=729 below 0.5883: {M(9) < 0.5883}; float margin {0.5882 - M(9):.4f}")
# sanity: M(T) dominates exact/upper values in [T^3,(T+1)^3) for T=7,8 (not needed, a check of the derivation)
for T in (7, 8):
    worst = max(float(v) for p, v in vals.items() if T ** 3 <= p < (T + 1) ** 3)
    out.append(f"sanity T={T}: max actual {worst:.5f} <= M(T)={M(T):.5f}: {worst <= M(T)}")
# Menon 5.2 final constants for p>=256
a = Fraction(833, 576) ** 3 * Fraction(529, 4352)
out.append(f"Menon p>=256: (833/576)^3*529/4352 = {float(a):.5f} < 1/2: {a < Fraction(1, 2)}; cube root 1/2 = {0.5 ** (1/3):.5f} < 7/8: {Fraction(7,8)**3 > Fraction(1,2)}")
out.append(f"(35/8)*(17/10)*(7/36) = {float(Fraction(35,8)*Fraction(17,10)*Fraction(7,36)):.5f} = 833/576: {Fraction(35,8)*Fraction(17,10)*Fraction(7,36)==Fraction(833,576)}")
print("\n".join(out))


# Close Menon (8): polynomial identity (degree <= 7, checked at 9 points) and Pi_p^3 bound for 11 <= p < 729.
def lhs(m):
    return (12 * m + 5) * ((6 * m - 2) * 6 * m) ** 3 - (12 * m - 7) * ((6 * m - 1) * (6 * m + 1)) ** 3


def rhs(m):
    M_ = m - 1
    return 29808 * M_ ** 4 + 109296 * M_ ** 3 + 149796 * M_ ** 2 + 90948 * M_ + 20633


assert all(lhs(m) == rhs(m) for m in range(2, 11))
ok = True
for p in PR:
    if 11 <= p < 729:
        Pi = Fraction(1)
        for q in PR:
            if q >= p:
                break
            Pi *= Fraction(q, q - 1)
        ok &= Pi ** 3 <= Fraction(35, 8) ** 3 * Fraction(2 * p + 17, 17)
assert ok
print("Menon (8): polynomial identity holds (9 points, degree<=7), RHS coefficients positive; Pi_p^3 <= (35/8)^3(2p+17)/17 for all primes 11<=p<729: True")
