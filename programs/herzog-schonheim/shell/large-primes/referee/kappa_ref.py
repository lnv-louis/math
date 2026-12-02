"""Referee's own kappa computation (independent of the author's kappa*.py).

kappa(X) = min over nonempty coset families of |union| / (|X| * dens(U [X:L_j] Z)).
Reduction: dens depends only on the divisibility-minimal indices, and dropping
cosets only shrinks the union, so it suffices to take one coset per index of a
divisibility antichain D.  The first coset is moved (left translation, then
conjugation) to a subgroup that is a conjugacy-class representative; all later
indices range over ALL cosets of ALL subgroups of that index.

Modes:
  exact  : exact minimum union per antichain (branch and bound on union size).
  thresh : certify union >= tau*|X|*dens for every family (prune when reached);
           a pairwise Bonferroni bound with max |L cap K| is tried first.
Usage: python3 kappa_ref.py NAME exact|thresh [tau_num tau_den]
"""
import ast
import sys
from fractions import Fraction
from itertools import combinations
from math import lcm

DIR = ""


def load(name):
    with open(DIR + name + ".dat") as f:
        n, tab, subs = ast.literal_eval(f.read())
    return n, tab, subs


def build(n, tab, subs):
    """Return dict index -> list of (cls, subgroup_mask, [coset masks])."""
    by_index = {}
    for cls, els in subs:
        d = n // len(els)
        smask = 0
        for e in els:
            smask |= 1 << e
        seen = set()
        cos = []
        for x in range(n):
            m = 0
            for e in els:
                m |= 1 << tab[x][e]
            if m not in seen:
                seen.add(m)
                cos.append(m)
        assert len(cos) == d
        by_index.setdefault(d, []).append((cls, smask, cos))
    return by_index


def dens(D):
    M = 1
    for d in D:
        M = lcm(M, d)
    c = sum(1 for k in range(M) if any(k % d == 0 for d in D))
    return Fraction(c, M)


def antichains(idx):
    idx = sorted(idx)
    out = []

    def rec(i, cur):
        if cur:
            out.append(tuple(cur))
        for j in range(i, len(idx)):
            d = idx[j]
            if all(d % c != 0 and c % d != 0 for c in cur):
                cur.append(d)
                rec(j + 1, cur)
                cur.pop()

    rec(0, [])
    return out


def first_reps(by_index, d):
    seen = set()
    reps = []
    for cls, smask, _ in by_index[d]:
        if cls not in seen:
            seen.add(cls)
            reps.append(smask)
    return reps


def all_cosets(by_index, d):
    return [c for _, _, cos in by_index[d] for c in cos]


def exact_min(by_index, D, counter):
    D = list(D)
    lists = [None] + [all_cosets(by_index, d) for d in D[1:]]
    best = [10 ** 9]

    def rec(k, u):
        counter[0] += 1
        if u.bit_count() >= best[0]:
            return
        if k == len(D):
            best[0] = u.bit_count()
            return
        for c in lists[k]:
            rec(k + 1, u | c)

    for s in first_reps(by_index, D[0]):
        rec(1, s)
    return best[0]


def maxint(by_index):
    """m[(d,e)] = max |L cap K| over subgroups L, K of indices d, e."""
    m = {}
    ks = sorted(by_index)
    for d in ks:
        for e in ks:
            best = 0
            for _, a, _ in by_index[d]:
                for _, b, _ in by_index[e]:
                    best = max(best, (a & b).bit_count())
            m[(d, e)] = best
    return m


def bonf(n, D, m):
    best = Fraction(0)
    for r in range(1, len(D) + 1):
        for S in combinations(D, r):
            v = sum(Fraction(n, d) for d in S) - sum(m[(a, b)] for a, b in combinations(S, 2))
            best = max(best, v)
    return best


def thresh_fail(by_index, D, T, counter):
    """Return a family (list of masks) with union < T, or None."""
    D = list(D)
    lists = [None] + [all_cosets(by_index, d) for d in D[1:]]
    path = []

    def rec(k, u):
        counter[0] += 1
        if u.bit_count() >= T:
            return False
        if k == len(D):
            return True
        for c in lists[k]:
            path.append(c)
            if rec(k + 1, u | c):
                return True
            path.pop()
        return False

    for s in first_reps(by_index, D[0]):
        path[:] = [s]
        if rec(1, s):
            return list(path)
    return None


def main():
    name, mode = sys.argv[1], sys.argv[2]
    n, tab, subs = load(name)
    by_index = build(n, tab, subs)
    idx = [d for d in by_index if d > 1]
    acs = antichains(idx)
    print(f"group {name} order {n} subgroups {len(subs)} indices {sorted(idx)} antichains {len(acs)}")
    counter = [0]
    if mode == "exact":
        kmin = Fraction(1)
        below = []
        for D in acs:
            dn = dens(D)
            u = exact_min(by_index, D, counter)
            ratio = Fraction(u) / (n * dn)
            if ratio < 1:
                below.append((D, u, n * dn, ratio))
            kmin = min(kmin, ratio)
        for D, u, t, r in sorted(below, key=lambda z: z[3]):
            print(f"  antichain {D} min_union {u} n*dens {t} ratio {r} ({float(r):.5f})")
        print(f"RESULT {name} kappa = {kmin} ({float(kmin):.6f}); antichains below 1: {len(below)}; nodes {counter[0]}")
    else:
        tau = Fraction(int(sys.argv[3]), int(sys.argv[4]))
        m = maxint(by_index)
        nb = 0
        nd = 0
        fails = []
        worst_bonf = None
        for D in acs:
            T = tau * n * dens(D)
            b = bonf(n, D, m)
            if b >= T:
                nb += 1
                continue
            nd += 1
            fam = thresh_fail(by_index, D, T, counter)
            if fam is not None:
                u = 0
                for c in fam:
                    u |= c
                fails.append((D, u.bit_count(), T))
        print(f"tau {tau}: antichains settled by Bonferroni {nb}, by DFS {nd}, DFS nodes {counter[0]}")
        for f in fails:
            print("  FAIL", f)
        print(f"RESULT {name} kappa >= {tau}: {'YES' if not fails else 'NO'}")


if __name__ == "__main__":
    main()
