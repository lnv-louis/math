"""Slice constraint (SC) test for r with U = Div(r) forced (notone.py), A5.
SC_pi: for a part (l,h) with (h)_pi > 1:  Lambda_pi >= 1/(l*h_{pi'}),
where Lambda_pi = sum of 1/d over parts with (h)_pi > 1.
Fixpoint: Lbar_pi = W{d : d has a non-excluded pi-local rep}; a rep (l,h) is excluded if
1/(l h_pi') > Lbar_pi for some pi; d is excluded if all reps are excluded.
Then bound max over up-sets A,B (pi(A)+pi(B) <= 1) of W(Sh(A,B,Div) minus excluded):
  W <= W(C) + max_B [W(LB.B \\ C) - t pi(B)] + max_A [W(5A \\ C) - t pi(A)] + t,  C = LC.Div \\ excl.
Exact Fractions. Usage: python3 -B sc.py r [t ...]"""
from common import *
from itertools import combinations
r = int(sys.argv[1])
ts = [Fr(x) for x in sys.argv[2:]] or [Fr(0)]
divs = divisors(r)
ps = sorted(factor(r))
reps = {}
for h in divs:
    for l in LA + LB + LC:
        reps.setdefault(l * h, []).append((l, h))


def part(n, P):  # P-part of n
    out = 1
    for p in P:
        while n % p == 0:
            out *= p
            n //= p
    return out


pis = [set(c) for k in range(1, len(ps) + 1) for c in combinations(ps, k)]
excl = set()  # excluded reps
while True:
    alive = {d: [x for x in rs if x not in excl] for d, rs in reps.items()}
    Lbar = {}
    for P in pis:
        Lbar[frozenset(P)] = W({d for d, rs in alive.items() if any(part(h, P) > 1 for (l, h) in rs)})
    new = set()
    for d, rs in alive.items():
        for (l, h) in rs:
            for P in pis:
                if part(h, P) > 1 and Fr(1, l * (h // part(h, P))) > Lbar[frozenset(P)]:
                    new.add((l, h))
                    break
    if not new:
        break
    excl |= new
dead = sorted(d for d, rs in reps.items() if all(x in excl for x in rs))
print(r, "excluded reps:", sorted(excl, key=lambda x: x[0] * x[1]))
print(r, "excluded d:", dead, "weight", float(W(dead)))
for P in pis:
    print("  Lbar", sorted(P), float(Lbar[frozenset(P)]))
deadset = set(dead)
ok_rep = lambda l, h: (l, h) not in excl
C = {l * h for h in divs for l in LC if ok_rep(l, h)}
ups = [D for D in upsets(r)]
for t in ts:
    mb = max(W({l * h for h in B for l in LB if ok_rep(l, h)} - C) - t * pi(r, B) for B in ups)
    ma = max(W({5 * h for h in A if ok_rep(5, h)} - C) - t * pi(r, A) for A in ups)
    bound = W(C) + mb + ma + t
    print(r, "t =", t, "bound on nu:", bound, float(bound), "=> SETTLED" if bound < 1 else "=> not settled", flush=True)
