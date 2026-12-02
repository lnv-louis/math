# Referee item 5b: scope of the cited Theorem 11 for every T11S/T11LP pair with n <= 6719 (census why fields as data).
# Checks r0*m = r, r0 {2,3,5}-smooth, gcd(m,30)=1, S = primes(r0) != {2,3,5}; sigma(m)/m and product recomputed;
# c_S recomputed by an own implementation of the Lemma 12 peel (own lattice), compared with the cited value and with
# the MIXED.md table; brute-force Crit R (crit.py) <= cited product.
import io, re, contextlib
from fractions import Fraction as Fr
from math import gcd
with contextlib.redirect_stdout(io.StringIO()):
    import ref_check as R
    import crit as C

def sigma(m): return sum(d for d in range(1, m + 1) if m % d == 0)
def split(l, S):
    s = 1
    for p in S:
        while l % p == 0: l //= p; s *= p
    return l, s  # (t = non-S part, s = S-part)

def cS(F, S):
    lam = R.LAM[F]
    cls = {"A": [l for l in lam if l == 5], "B": [l for l in lam if l % 6 == 0 and l % 5 != 0]}
    cls["C"] = [l for l in lam if l not in cls["A"] and l not in cls["B"]]
    ts = sorted(set(split(l, S)[0] for l in lam))
    cU = cA = cB = Fr(0)
    for t in ts:
        sl = {X: R.minimal([split(l, S)[1] for l in cls[X] if split(l, S)[0] == t]) if any(split(l, S)[0] == t for l in cls[X]) else [] for X in "ABC"}
        SU = sl["C"]
        prod = Fr(1)
        for s in SU: prod *= 1 - Fr(1, s)
        cU += Fr(1, t) * (1 - prod)
        for X in "AB":
            v = Fr(0)
            for s in sl[X]:
                we = max([Fr(s, R.lcm(s, u)) for u in SU], default=Fr(0))
                v += Fr(1, s) * (1 - we)
            if X == "A": cA += Fr(1, t) * v
            else: cB += Fr(1, t) * v
    PiS = R.Pi(S)
    return PiS * cU + PiS * max(cA, cB), (PiS * cU, PiS * cA, PiS * cB)

TABLE = {  # MIXED.md section 3 table, transcribed: S -> (A5, SL(2,5), A6)
    (): ("31/60", "71/120", "11/20"), (2,): ("2/3", "2/3", "23/30"), (3,): ("7/10", "4/5", "27/40"),
    (5,): ("7/12", "2/3", "61/96"), (2, 3): ("9/10", "9/10", "9/10"), (2, 5): ("3/4", "3/4", "31/36"),
    (3, 5): ("25/32", "57/64", "49/64")}
COL = {"60#1": 0, "120#1": 1, "360#1": 2}

out = []
bad = []
for n, F, r, rule, why in C.cen:
    if rule not in ("T11S", "T11LP"): continue
    m = re.search(r"r0=(\d+) m=(\d+) c(?:_S|\(F,r0\))=([\d/]+) sigma\(m\)/m=([\d/]+) product=([\d/]+)", why)
    r0, mm, c, sg, pr = int(m.group(1)), int(m.group(2)), Fr(m.group(3)), Fr(m.group(4)), Fr(m.group(5))
    S = tuple(R.primes_of(r0)) if r0 > 1 else ()
    ok = (r0 * mm == r and set(S) <= {2, 3, 5} and gcd(mm, 30) == 1 and set(S) != {2, 3, 5}
          and Fr(sigma(mm), mm) == sg and c * sg == pr and pr < 1)
    Rv = C.crit(F, r)[0]
    ok = ok and Rv <= pr
    note = ""
    if rule == "T11S":
        mine, parts = cS(F, S)
        tab = Fr(TABLE[S][COL[F]]) if F in COL else None
        ok = ok and mine == c and (tab is None or tab == c)
        note = "c_S(own)=%s table=%s" % (mine, tab)
    else:
        note = "LP constant c(F,r0) cited from MIXED.md s3 (c(A5,12)=559/720); Crit R=%s = product" % Rv
    if not ok: bad.append((n, F))
    out.append("n=%d F=%s %s r=%d r0=%d m=%d S=%s c=%s sigma/m=%s product=%s CritR=%s %s ok=%s" % (n, F, rule, r, r0, mm, list(S), c, sg, pr, Rv, note, ok))
out.append("T11 scope failures: %s (of %d)" % (bad, len(out)))
print("\n".join(out[-12:]))
open(__import__("os").path.dirname(__import__("os").path.abspath(__file__)) + "/" + "t11scope.log", "w").write("\n".join(out) + "\n")
