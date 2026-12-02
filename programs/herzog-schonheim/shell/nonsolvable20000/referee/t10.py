# Brute-force Crit(F, r) of MIXED.md Theorem 10 for the pairs part2.py left open. Own up-set enumeration.
import pickle, sys
from common import *

LAM = load_lam()
rule = pickle.load(open(HERE + "part2.pkl", "rb"))
left = sorted(p for p, x in rule.items() if x == "LEFT")
if len(sys.argv) > 1 and sys.argv[1] != "ctrl":
    left = [p for p in left if p[0] in [int(a) for a in sys.argv[1:]]]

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
    return res  # includes empty set

def crit(lam, r):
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
    # pi_r(X) * r = sum phi(r/g)
    cnt = {X: sum(phi(r // g) for g in X) for X in ups}
    mA = {X: mk(LA, X) for X in ups}; mB = {X: mk(LB, X) for X in ups}; mC = {X: mk(LC, X) for X in ups}
    best, arg, ntr = Fr(0), None, 0
    for U in ups:
        if not U: continue
        subs = [X for X in ups if X <= U]
        for A in subs:
            a = mC[U] | mA[A]
            for B in subs:
                ntr += 1
                den = max(cnt[U], cnt[A] + cnt[B])
                w = weight(a | mB[B])
                # ratio W(Sh) / max(pi(U), pi(A)+pi(B)) = (w/L) / (den/r)
                if w * r * best.denominator > best.numerator * L * den:
                    best, arg = Fr(w * r, L * den), (sorted(U), sorted(A), sorted(B))
    return best, ntr, len(ups), arg

out = []
MAIN = __name__ == "__main__"
if not MAIN: left = []
if MAIN and sys.argv[1:] == ["ctrl"]:
    left = []
    for F, r, exp in [("60#1", 14, "71/105"), ("360#1", 28, "57/70"), ("120#1", 42, "559/630"), ("60#1", 42, "263/315")]:
        R = crit(LAM[F], r)[0]
        s = "control R(%s,%d)=%s expected %s match=%s" % (F, r, R, exp, R == Fr(exp))
        print(s); out.append(s)
for n, F in left:
    r = n // int(F.split("#")[0])
    R, ntr, nu, arg = crit(LAM[F], r)
    s = "T10 n=%d F=%s r=%d upsets=%d triples=%d R=%s (%.4f) Crit=%s argmax U=%s A=%s B=%s" % (
        n, F, r, nu, ntr, R, float(R), R < 1, arg[0], arg[1], arg[2])
    print(s, flush=True); out.append(s)
if MAIN: open(HERE + "t10_%s.out" % ("_".join(sys.argv[1:]) or "all"), "w").write("\n".join(out) + "\n")
