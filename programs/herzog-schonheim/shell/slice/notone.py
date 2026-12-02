"""Bound the Theorem-10 ratio over all triples with 1 not in U (A5).
ratio(A,B,U) <= W(LC.U)/pi(U) + max(alpha_U, beta_U), where
alpha_U = max_{A<=U} W(5A \\ LC.U)/pi(A), beta_U = max_{B<=U} W(LB.B \\ LC.U)/pi(B).
(Union bound on Sh = LC.U u (LB.B \\ LC.U) u (5A \\ LC.U); then pi(A)+pi(B) <= max(...).)
Float screen; the top U is recomputed exactly. Usage: python3 -B notone.py r"""
from common import *
r = int(sys.argv[1])
ups = [U for U in upsets(r) if U]
divs = divisors(r)
univ = sorted({l * h for h in divs for l in LA + LB + LC})
pos = {d: i for i, d in enumerate(univ)}
wt = [1.0 / d for d in univ]
nb = (len(univ) + 7) // 8
tab = [[sum(wt[8 * c + j] for j in range(8) if (b >> j) & 1 and 8 * c + j < len(univ)) for b in range(256)] for c in range(nb)]


def Wf(mask):
    s = 0.0
    c = 0
    while mask:
        s += tab[c][mask & 255]
        mask >>= 8
        c += 1
    return s


def bm(S):
    m = 0
    for d in S:
        m |= 1 << pos[d]
    return m


dpos = {d: i for i, d in enumerate(divs)}
info = []
for D in ups:
    info.append((sum(1 << dpos[g] for g in D), float(pi(r, D)), bm({l * h for h in D for l in LB}), bm({5 * h for h in D}), D))
best = (0.0, None)
for (um, upi, _, _, U) in info:
    if 1 in U:
        continue
    lcu = bm({l * h for h in U for l in LC})
    nl = ~lcu
    a = b = 0.0
    for (dm, dpi, lbm, am, D) in info:
        if dm & ~um:
            continue
        b = max(b, Wf(lbm & nl) / dpi)
        a = max(a, Wf(am & nl) / dpi)
    q = Wf(lcu) / upi + max(a, b)
    if q > best[0]:
        best = (q, U, a, b)
print(r, "max over U without 1 of bound:", best[0], "at U heads", sorted(best[1])[:8], "alpha,beta", best[2], best[3], flush=True)
