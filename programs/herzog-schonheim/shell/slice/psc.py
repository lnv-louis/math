"""Theorem 13 + pointwise slice constraint (PSC) for r with a normal Sylow p-subgroup of order p.
PSC: local coverage l(y) is constant on P-cosets, so Lambda_p >= E_C[max_{local i hitting C} 1/l_i];
with Sun in Q/P (layer cake): if a local pair (l0, p*h0) with h0 = 1 is used, a local pair (l, p*h)
with 1/l > 1/l0 forces Lambda_p >= 1/l0 + (1/l - 1/l0) * pi_{r/p}(up h).
Case split on whether the base pair (l0, p) is used. Exact Fractions.
Usage: python3 -B psc.py r p l0 t [l_excluded ...]  (extra pairs (l, p) assumed unused)"""
from common import *
from itertools import combinations
r, p, l0, t = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), Fr(sys.argv[4])
X0 = {(int(x), p) for x in sys.argv[5:]}
divs = divisors(r)
ps = sorted(factor(r))
reps = {}
for h in divs:
    for l in LA + LB + LC:
        reps.setdefault(l * h, []).append((l, h))


def part(n, P):
    out = 1
    for q in P:
        while n % q == 0:
            out *= q
            n //= q
    return out


pis = [set(c) for k in range(1, len(ps) + 1) for c in combinations(ps, k)]


def fixpoint(excl0, base):
    excl = set(excl0)
    while True:
        alive = {d: [x for x in rs if x not in excl] for d, rs in reps.items()}
        Lbar = {frozenset(P): W({d for d, rs in alive.items() if any(part(h, P) > 1 for (l, h) in rs)}) for P in pis}
        new = set()
        for d, rs in alive.items():
            for (l, h) in rs:
                if any(part(h, P) > 1 and Fr(1, l * (h // part(h, P))) > Lbar[frozenset(P)] for P in pis):
                    new.add((l, h))
                elif base and h % p == 0 and Fr(1, l) > Fr(1, l0):
                    need = Fr(1, l0) + (Fr(1, l) - Fr(1, l0)) * pi(r // p, {g for g in divisors(r // p) if g % (h // p) == 0})
                    if need > Lbar[frozenset({p})]:
                        new.add((l, h))
        if not new:
            return excl, Lbar
        excl |= new


def bound(excl):
    ok = lambda l, h: (l, h) not in excl
    C = {l * h for h in divs for l in LC if ok(l, h)}
    ups = upsets(r)
    mb = max(W({l * h for h in B for l in LB if ok(l, h)} - C) - t * pi(r, B) for B in ups)
    ma = max(W({5 * h for h in A if ok(5, h)} - C) - t * pi(r, A) for A in ups)
    return W(C) + mb + ma + t


for case, (e0, base) in {"base used": (set(X0), True), "base unused": (X0 | {(l0, p)}, False)}.items():
    excl, Lbar = fixpoint(e0, base)
    dead = sorted(d for d, rs in reps.items() if all(x in excl for x in rs))
    b = bound(excl)
    print(r, f"assume unused {sorted(X0)}; case ({l0},{p}) {case}: Lbar_{p} = {float(Lbar[frozenset({p})]):.5f}; excluded d {dead}; bound {b} = {float(b):.5f}",
          "< 1" if b < 1 else ">= 1", flush=True)
