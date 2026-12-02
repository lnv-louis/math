"""Class splits with the joint two-class peel (lemma.md, Lemma J).  Exact Fractions.
Run: python3 -B joint.py   (reads split.pkl for the groups and lattices, writes joint.pkl; prints joint.log)

Lemma J (one pair of single-shift classes k, j; class 0 with shifts Sigma_0, t in Sigma_0):
  b = Sigma_k, c = Sigma_j, w(e) = gcd(t, gcd(b, c))/t  (e = least vector with b+e >= t and c+e >= t),
  m = lcm(b, c), A = 1 - w(e), 0 <= delta <= A/m:
  W(X u (E_k+b) u (E_j+c)) <= (GP(Sigma_0) + delta) W(U) + (A/b - delta) W(E_k) + (A/c - delta) W(E_j),
  X = U_{t' in Sigma_0} (U + t').  All other classes: rule (ii) against Sigma_0, then the union bound (iii).
gamma is the Lean one (pairwise non-coprime representatives), unchanged.
"""
import os
import pickle
from fractions import Fraction as Fr
from itertools import combinations
from math import gcd, lcm

from split import GP, HERE, PEEL, Pi, minimal, set_partitions, supp


def feasible_sets(classes):
    sups = [sorted(set(supp(x) for x in cl), key=sorted) for cl in classes]

    def ok(S):
        def bt(i, chosen):
            if i == len(S):
                return True
            return any(all(s & t for t in chosen) and bt(i + 1, chosen + [s]) for s in sups[S[i]])
        return bt(0, [])

    return [S for r in range(1, len(classes) + 1) for S in combinations(range(len(classes)), r) if ok(S)]


def best_delta(c0, cs, feas, k, j, dmax):
    """min over delta in [0, dmax] of c0 + delta + max_S sum_S (c - delta [k or j in S]) (convex, piecewise linear)."""
    lines = [(sum(cs[i] for i in S), sum(1 for i in S if i in (k, j)), S) for S in feas] or [(Fr(0), 0, ())]
    cand = {Fr(0), dmax}
    for (a1, n1, _), (a2, n2, _) in combinations(lines, 2):
        if n1 != n2:
            d = (a1 - a2) / (n1 - n2)
            if 0 <= d <= dmax:
                cand.add(d)
    best = None
    for d in sorted(cand):
        g, S = max(((a - n * d, S) for a, n, S in lines), key=lambda x: x[0])
        v = c0 + d + g
        if best is None or v < best[0]:
            best = (v, d, g, S)
    return best


def evaluate_joint(Lam, blocks, zero):
    members = [[x for x in Lam if supp(x) in set(b)] for b in blocks]
    L0 = members[zero] if zero is not None else []
    S0 = minimal(L0)
    c0, cert0 = GP(S0) if S0 else (Fr(0), "empty")
    cls, cs, info = [], [], []
    for jj, mem in enumerate(members):
        if jj == zero:
            continue
        Sk = minimal(mem)
        ck, cert, rule = PEEL(Sk, S0)
        cls.append(mem)
        cs.append(ck)
        info.append([Sk, ck, cert, rule, sorted(sorted(s) for s in blocks[jj])])
    feas = feasible_sets(cls)
    g0 = max([sum(cs[i] for i in S) for S in feas] or [Fr(0)])
    best = (c0 + g0, None, cs, c0)
    for k, j in combinations(range(len(cls)), 2):
        if len(info[k][0]) != 1 or len(info[j][0]) != 1:
            continue
        b, c = info[k][0][0], info[j][0][0]
        for t in S0:
            we = Fr(gcd(t, gcd(b, c)), t)
            A, m = 1 - we, lcm(b, c)
            cs2 = list(cs)
            cs2[k], cs2[j] = A / b, A / c
            v, d, g, S = best_delta(c0, cs2, feas, k, j, A / m)
            if v < best[0]:
                cs3 = list(cs2)
                cs3[k] -= d
                cs3[j] -= d
                best = (v, dict(k=k, j=j, t=t, b=b, c=c, we=we, m=m, dmax=A / m, delta=d), cs3, c0 + d)
    v, J, csf, c0f = best
    if J:
        for i in (J["k"], J["j"]):
            info[i][1] = csf[i]
            info[i][2] = "Lemma J pair (%d,%d) vs t=%d: (1-%s)/%d - delta, delta=%s" % (
                J["b"], J["c"], J["t"], J["we"], info[i][0][0], J["delta"])
            info[i][3] = "J"
    gS = max(feas, key=lambda S: sum(csf[i] for i in S)) if feas else ()
    gam = sum(csf[i] for i in gS) if feas else Fr(0)
    assert c0f + gam == v
    return v, dict(L0=L0, S0=S0, c0=c0f, c0_GP=c0, cert0=cert0 + ("" if not J else " + delta=%s (Lemma J)" % J["delta"]),
                   classes=cls, info=[tuple(x) for x in info], gamma=gam, gamma_S=gS, joint=J)


def search_joint(Lam):
    atoms = sorted(set(supp(x) for x in Lam), key=lambda s: (len(s), sorted(s)))
    best = None
    for part in set_partitions(atoms):
        for zero in [None] + list(range(len(part))):
            v, d = evaluate_joint(Lam, part, zero)
            if best is None or v < best[0]:
                best = (v, d, part, zero)
    # canonical form: merge c_k = 0 classes (not in the Lemma J pair) into class 0
    v, d, part, zero = best
    if zero is not None:
        rest = [jj for jj in range(len(part)) if jj != zero]
        pair = set() if not d["joint"] else {d["joint"]["k"], d["joint"]["j"]}
        nz = [rest[k] for k, inf in enumerate(d["info"]) if inf[1] == 0 and k not in pair]
        if nz:
            merged = list(part[zero]) + [s for jj in nz for s in part[jj]]
            part2 = [merged] + [part[jj] for jj in rest if jj not in nz]
            v2, d2 = evaluate_joint(Lam, part2, 0)
            assert v2 <= v and d2["S0"] == d["S0"], (v, v2)
            best = (v2, d2, part2, 0)
    return best


if __name__ == "__main__":
    res, opens, names = pickle.load(open(os.path.join(HERE, "split.pkl"), "rb"))
    out = {}
    for F in sorted(res, key=lambda f: tuple(map(int, f.split("#")))):
        Lam, ps, L, T, best = res[F]
        if best is None:
            out[F] = res[F]
            continue
        bj = search_joint(Lam)
        assert bj[0] <= best[0]
        assert bj[0] >= L, (F, bj[0], L)   # Lemma LB: below L would mean a bug in Lemma J or its use
        out[F] = (Lam, ps, L, T, bj)
        J = bj[1]["joint"]
        print("%-8s %-30s old=%s new c0+gamma=%s Pi(F)*new=%s %s %s" % (
            F, names[F][:30], best[0], bj[0], Pi(ps) * bj[0], "OK" if Pi(ps) * bj[0] <= 1 else "NO",
            "" if not J else "J(b=%d,c=%d,t=%d,delta=%s) c0=%s ck=%s" % (
                J["b"], J["c"], J["t"], J["delta"], bj[1]["c0"], [str(x[1]) for x in bj[1]["info"]])))
    pickle.dump((out, opens, names), open(os.path.join(HERE, "joint.pkl"), "wb"))
