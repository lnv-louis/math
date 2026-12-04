# Brute-force Crit(F, r) (MIXED.md Theorem 10) for the LEFT pairs of census_main.pkl. Copied up-set/crit code
# from the N20000 referee t10.py, with a chunk option over U. argv: mode [args]
#   count                       -> up-set counts per LEFT pair
#   run n F [k K]               -> R for one pair, U-chunk k of K (default whole)
import pickle, sys
from common_ref import *
import census as C

def upsets(r):
    D = sorted(divisors(r), reverse=True)
    res = []
    def rec(i, S):
        if i == len(D):
            res.append(frozenset(S)); return
        d = D[i]
        rec(i + 1, S)
        if all((m in S) for m in D[:i] if m % d == 0):
            rec(i + 1, S | {d})
    rec(0, frozenset())
    return res

def crit(lam, r, k=0, K=1):
    LA = [l for l in lam if l == 5]
    LB = [l for l in lam if l % 6 == 0 and l % 5 != 0]
    LC = [l for l in lam if l not in LA and l not in LB]
    ups = upsets(r)
    elems = sorted(set(l * g for l in lam for g in divisors(r)))
    idx = {e: i for i, e in enumerate(elems)}
    L = 1
    for e in elems: L = lcm(L, e)
    wt = [L // e for e in elems]
    nb = (len(elems) + 7) // 8
    tabs = []
    for c in range(nb):
        t = [0] * 256
        for byte in range(256):
            t[byte] = sum(wt[8 * c + b] for b in range(8) if byte >> b & 1 and 8 * c + b < len(elems))
        tabs.append(t)
    def weight(m):
        s, c = 0, 0
        while m:
            s += tabs[c][m & 255]; m >>= 8; c += 1
        return s
    def mk(Ls, X):
        m = 0
        for l in Ls:
            for g in X: m |= 1 << idx[l * g]
        return m
    cnt = {X: sum(phi(r // g) for g in X) for X in ups}
    mA = {X: mk(LA, X) for X in ups}; mB = {X: mk(LB, X) for X in ups}; mC = {X: mk(LC, X) for X in ups}
    best, arg, ntr = Fr(0), None, 0
    Us = [U for U in ups if U][k::K]
    for U in Us:
        subs = [X for X in ups if X <= U]
        if not LA: subsA = [frozenset()]
        else: subsA = subs
        for A in subsA:
            a = mC[U] | mA[A]
            for B in subs:
                ntr += 1
                den = max(cnt[U], cnt[A] + cnt[B])
                w = weight(a | mB[B])
                if w * r * best.denominator > best.numerator * L * den:
                    best, arg = Fr(w * r, L * den), (sorted(U), sorted(A), sorted(B))
    return best, ntr, len(ups), arg

if __name__ == "__main__":
    rule, info = pickle.load(open(OWN + "census_main.pkl", "rb"))
    left = sorted(p for p, x in rule.items() if x == "LEFT")
    if sys.argv[1] == "count":
        for n, F in left:
            r = n // int(F.split("#")[0])
            print(n, F, r, len(upsets(r)), "star=%s" % star(C.LAM[F]))
    elif sys.argv[1] == "ctrl":
        for F, r, exp in [("60#1", 14, "71/105"), ("360#1", 28, "57/70"), ("120#1", 42, "559/630"), ("60#1", 42, "263/315"),
                          ("120#1", 126, "1783/1890")]:
            R = crit(C.LAM[F], r)[0]
            print("control R(%s,%d)=%s expected %s match=%s" % (F, r, R, exp, R == Fr(exp)))
    elif sys.argv[1] == "run":
        n, F = int(sys.argv[2]), sys.argv[3]
        k, K = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
        r = n // int(F.split("#")[0])
        R, ntr, nu, arg = crit(C.LAM[F], r, k, K)
        print("T10 n=%d F=%s r=%d chunk=%d/%d upsets=%d triples=%d R=%s (%.4f) Crit=%s argmax U=%s A=%s B=%s" % (
            n, F, r, k, K, nu, ntr, R, float(R), R < 1, arg[0], arg[1], arg[2]), flush=True)
