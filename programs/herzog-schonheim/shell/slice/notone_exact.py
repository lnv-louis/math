"""Exact recheck of notone.py: recompute the bound with Fractions for every U (1 not in U)
whose float bound exceeds a threshold. Usage: python3 -B notone_exact.py r thr"""
from common import *
r, thr = int(sys.argv[1]), float(sys.argv[2])
ups = [U for U in upsets(r) if U]
divs = divisors(r)
P = {D: pi(r, D) for D in ups}
F = {D: float(P[D]) for D in ups}
LBs = {D: {l * h for h in D for l in LB} for D in ups}
As = {D: {5 * h for h in D} for D in ups}
Wd = {}
def Wfl(S):
    return sum(1.0 / d for d in S)
worst = Fr(0)
n = 0
for U in ups:
    if 1 in U:
        continue
    lcu = {l * h for h in U for l in LC}
    subs = [D for D in ups if D <= U]
    a = max(Wfl(As[D] - lcu) / F[D] for D in subs)
    b = max(Wfl(LBs[D] - lcu) / F[D] for D in subs)
    if Wfl(lcu) / F[U] + max(a, b) <= thr:
        continue
    n += 1
    ae = max(W(As[D] - lcu) / P[D] for D in subs)
    be = max(W(LBs[D] - lcu) / P[D] for D in subs)
    q = W(lcu) / P[U] + max(ae, be)
    worst = max(worst, q)
print(r, "U rechecked exactly:", n, "max exact bound:", worst, float(worst), "< 1" if worst < 1 else ">= 1", flush=True)
