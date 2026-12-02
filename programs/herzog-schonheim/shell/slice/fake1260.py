"""Index-level witness at r = 1260 for the single-part SC system (Theorem 13), not for SL(b) with several parts per slice: a set V of pairs (l, h) with distinct products l*h such that
every index-level constraint used in proofs3.md holds:
  Thm 10 (U = Div(r), A empty, B = Div(r)): W(V) = nu = 1 >= max(pi(U), pi(A)+pi(B)) = 1;
  Thm 9: sum_l pi(up H_l)/l <= s(A5)*nu = 31/60;
  SC_pi for every nonempty pi: Lambda_pi >= max over pi-local pairs of 1/(l*h_pi').
So Theorems 9, 10, 11 and the Slice Lemma together cannot settle r = 1260. Exact Fractions."""
from common import *
from itertools import combinations
r = 1260
divs = divisors(r)
ps = sorted(factor(r))
pis = [set(c) for k in range(1, len(ps) + 1) for c in combinations(ps, k)]


def part(n, P):
    out = 1
    for p in P:
        while n % p == 0:
            out *= p
            n //= p
    return out


# all B/C pairs; one rep per d: prefer the rep with the largest h (smallest SC demand)
rep = {}
for h in divs:
    for l in LB + LC:
        d = l * h
        if d == 42:
            continue
        if d not in rep or h > rep[d][1]:
            rep[d] = (l, h)
# keep (l,1) reps for l in LB+LC so that every H_l contains 1 (Thm 9 tight but valid)
for l in LB + LC:
    rep[l] = (l, 1)
target = W(rep) - 1
print("drop target", target)
cands = sorted(rep, reverse=True)[:400]
found = None
for k in range(1, 4):
    for D in combinations(cands, k):
        if W(D) == target:
            found = D
            break
    if found:
        break
print("dropped d:", found)
V = {d: rep[d] for d in rep if d not in found}
nu = W(V)
assert len(set(V)) == len(V)
heads = {}
for d, (l, h) in V.items():
    heads.setdefault(l, set()).add(h)
up = lambda H: {g for g in divs if any(g % h == 0 for h in H)}
thm9 = sum(pi(r, up(H)) / l for l, H in heads.items())
U = up({h for (l, h) in V.values()})
print("nu =", nu, "| pi(U) =", pi(r, U), "| Thm9 lhs", thm9, "<= 31/60:", thm9 <= Fr(31, 60))
ok = True
for P in pis:
    loc = [(d, l, h) for d, (l, h) in V.items() if part(h, P) > 1]
    Lam = W(d for d, l, h in loc)
    need = max((Fr(1, l * (h // part(h, P))) for d, l, h in loc), default=Fr(0))
    ok &= Lam >= need
    print("  pi", sorted(P), "Lambda", float(Lam), "max demand", float(need), "OK" if Lam >= need else "VIOLATED")
print("all SC hold:", ok)
