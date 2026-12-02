"""Random LSB falsification for every reported certificate, exact Fractions.  Run: python3 -B lsbtest.py [seed] [trials]

LSB: W( U+Sigma_0  u  U_k (E_k + Sigma_k) ) <= c0 W(U) + sum_k c_k W(E_k)  for up-sets E_k <= U <= N^P.
W(up(H)) is computed EXACTLY (no truncation): membership in up(H) depends only on min(x, M) with
M = coordinatewise max of the heads, so W = sum over the box [0,M] of [y in up(H)] * prod_p f_p(y_p),
f_p(j) = p^-j (j < M_p), f_p(M_p) = p^-M_p * p/(p-1) (closed-form tail).
Also: a generic test of Lemma X (random shift sets), and two negative controls that must FAIL:
  NC1: every constant multiplied by 19/20;  NC2: rule (ii) wrongly allowed to peel against OTHER classes' shifts.
"""
import os
import pickle
import random
import sys
from fractions import Fraction as Fr
from itertools import product

from split import GP, HERE, PEEL, Pi, primes_of

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 2744
TRIALS = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
rnd = random.Random(seed)


def vec(n, P):
    v = []
    for p in P:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        v.append(e)
    assert n == 1
    return tuple(v)


def W_many(sets, P):
    """Exact W(up(H)) for each head list H in sets, on one common box."""
    d = len(P)
    M = [0] * d
    for H in sets:
        for h in H:
            for i in range(d):
                M[i] = max(M[i], h[i])
    D = 1
    for i, p in enumerate(P):
        D *= p ** M[i] * (p - 1)
    a = [[(p - 1) * p ** (M[i] - j) if j < M[i] else p for j in range(M[i] + 1)] for i, p in enumerate(P)]
    pts = list(product(*[range(m + 1) for m in M]))
    wt = {}
    for y in pts:
        x = 1
        for i in range(d):
            x *= a[i][y[i]]
        wt[y] = x
    out = []
    for H in sets:
        Hs = set(H)
        inn = {}
        tot = 0
        for y in pts:                      # lexicographic order: y - e_i comes before y
            b = y in Hs
            if not b:
                for i in range(d):
                    if y[i] > 0 and inn[y[:i] + (y[i] - 1,) + y[i + 1:]]:
                        b = True
                        break
            inn[y] = b
            if b:
                tot += wt[y]
        out.append(Fr(tot, D))
    return out


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def rand_vec(d, hi):
    return tuple(rnd.randint(0, hi) for _ in range(d))


def lsb_trials(S0, Sk, c0, ck, P, trials):
    """Returns (violations, max ratio, argmax description)."""
    d = len(P)
    v0 = [vec(s, P) for s in S0]
    vk = [[vec(s, P) for s in S] for S in Sk]
    K = len(Sk)
    viol, best, arg = 0, Fr(0), None
    for t in range(trials):
        mode = rnd.random()
        if mode < 0.12:
            U = [tuple([0] * d)]
        else:
            U = [rand_vec(d, 2) for _ in range(rnd.randint(1, 3))]
        E = []
        for k in range(K):
            m = rnd.random()
            if m < 0.2:
                E.append([])
            elif m < 0.4:
                E.append(list(U))
            else:
                E.append([add(rnd.choice(U), rand_vec(d, 2)) for _ in range(rnd.randint(1, 2))])
        if t < 2 ** K:
            U = [tuple([0] * d)]
            E = [list(U) if (t >> k) & 1 else [] for k in range(K)]
        Kh = [add(u, s) for u in U for s in v0]
        for k in range(K):
            Kh += [add(e, s) for e in E[k] for s in vk[k]]
        ws = W_many([Kh, U] + E, P)
        lhs, wU, wE = ws[0], ws[1], ws[2:]
        rhs = c0 * wU + sum(ck[k] * wE[k] for k in range(K))
        r = lhs / rhs
        if r > best:
            best, arg = r, (U, E)
        if lhs > rhs:
            viol += 1
    return viol, best, arg


def shapes():
    res, opens, names = pickle.load(open(os.path.join(HERE, "split.pkl"), "rb"))
    sh = {}
    for F, (Lam, ps, L, T, best) in res.items():
        if best is None:
            continue
        v, d, part, zero = best
        key = (tuple(d["S0"]), tuple(tuple(inf[0]) for inf in d["info"]))
        sh.setdefault(key, dict(c0=d["c0"], ck=[inf[1] for inf in d["info"]], Fs=[], ps=ps, cert=Pi(ps) * v <= 1))["Fs"].append(F)
    return sh


if __name__ == "__main__":
    print("seed %d trials %d" % (seed, TRIALS))
    allok = True
    for (S0, Sk), info in sorted(shapes().items()):
        P = sorted(set(p for s in list(S0) + [x for S in Sk for x in S] for p in primes_of(s)) | {2, 3, 5, 7})
        v, mx, arg = lsb_trials(S0, Sk, info["c0"], info["ck"], P, TRIALS)
        allok &= v == 0
        print("%s Sigma0=%s classes=%s c0=%s ck=%s P=%s F=%s: violations %d, max ratio %s = %.6f"
              % ("CERT" if info["cert"] else "NOCERT(best split; constants valid, not a certificate)", list(S0), [list(s) for s in Sk], info["c0"], [str(c) for c in info["ck"]], P, info["Fs"], v, mx, float(mx)))
        # NC1: constants scaled by 19/20
        v1, mx1, _ = lsb_trials(S0, Sk, info["c0"] * Fr(19, 20), [c * Fr(19, 20) for c in info["ck"]], P, 400)
        # NC2: peel against other classes' shifts too (invalid)
        bad = []
        for k, S in enumerate(Sk):
            others = tuple(sorted(set(S0) | set(x for j, T in enumerate(Sk) if j != k for x in T)))
            bad.append(PEEL(tuple(S), others)[0])
        if bad != info["ck"]:
            v2, mx2, _ = lsb_trials(S0, Sk, info["c0"], bad, P, 400)
            nc2 = "violations %d/400 max ratio %.4f (wrong ck=%s)" % (v2, float(mx2), [str(c) for c in bad])
        else:
            nc2 = "n/a (same constants)"
        print("   NC1 (x19/20): violations %d/400 max ratio %.4f ;  NC2: %s" % (v1, float(mx1), nc2))
    # generic Lemma X test with random shift sets
    pool = [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 35, 42]
    P = [2, 3, 5, 7]
    viol, mx = 0, Fr(0)
    for t in range(TRIALS // 4):
        S0 = tuple(sorted(set(rnd.choice(pool) for _ in range(rnd.randint(1, 2)))))
        S = tuple(sorted(set(rnd.choice(pool) for _ in range(rnd.randint(1, 3)))))
        c0, c = GP(S0)[0], PEEL(S, S0)[0]
        v, m, _ = lsb_trials(S0, [S], c0, [c], P, 4)
        viol += v
        mx = max(mx, m)
    allok &= viol == 0
    print("LEMMA X generic: %d random (Sigma_0, Sigma) pairs x 4 up-set draws: violations %d, max ratio %s = %.6f"
          % (TRIALS // 4, viol, mx, float(mx)))
    print("ALL CERTS AND LEMMA X: %s" % ("PASS" if allok else "FAIL"))
