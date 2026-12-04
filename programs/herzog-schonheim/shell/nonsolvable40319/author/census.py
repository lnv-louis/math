# N40319 census: every (n, F), NMIN <= n <= NMAX, F perfect with |F| | n.
# Rules here: S1, T6, T11S (cheap); for the rest: class split value, Lemma LB, coprime Theorem-B value.
# T10 runs separately (t10run.py). Usage: python3 -B census.py NMIN NMAX
import sys, pickle
from collections import Counter
from common2 import *

NMIN, NMAX = int(sys.argv[1]), int(sys.argv[2])
LAM, SRC, MX, ZS = load_lam()
ORDER = {f: int(f.split("#")[0]) for f in LAM}
out = []
def say(*a):
    s = " ".join(str(x) for x in a); out.append(s); print(s, flush=True)

say("perfect F known:", len(LAM), " superset-only:", sorted(f for f in SRC if SRC[f].startswith("superset")))
pairs = [(n, F) for n in range(NMIN, NMAX + 1) for F in sorted(LAM, key=lambda f: (ORDER[f], f)) if n % ORDER[F] == 0]
rule, info = {}, {}
SPLIT, LB = {}, {}
for n, F in pairs:
    r = n // ORDER[F]
    P = primes_of(n)
    lam = LAM[F]
    if GP(minimal(lam)) * Pi(P) <= 1:
        rule[(n, F)] = "S1"; continue
    if star(lam) and set(P) <= {2, 3, 5}:
        rule[(n, F)] = "T6"; continue
    if star(lam) and set(primes_of(ORDER[F])) <= {2, 3, 5}:
        m = r
        for p in (2, 3, 5):
            while m % p == 0: m //= p
        S = [p for p in (2, 3, 5) if (r // m) % p == 0]
        v = cS(lam, S) * Fr(sigma(m), m)
        if v < 1:
            rule[(n, F)] = "T11S"; info[(n, F)] = str(v); continue
    if F not in LB: LB[F] = lowerLB(lam)
    if Pi(P) * LB[F] <= 1:
        if F not in SPLIT: SPLIT[F] = split_search(lam)
        v = SPLIT[F][0]
        if v is not None and Pi(P) * v <= 1:
            rule[(n, F)] = "SPLIT"; info[(n, F)] = (str(v), str(Pi(P) * v)); continue
    # index test F1S on the superset Lambda(G) <= Div(r)*(Lambda(F) u {1}) \ {1}, valid for every G
    LG = sorted(set(a * d for a in [1] + lam for d in divisors(r)) - {1})
    sv = s_value(LG)[0]
    info[(n, F)] = ("sB", str(sv))
    if sv < 1:
        sv2 = s_value_elem(LG)
        assert sv2 == sv, (n, F, sv, sv2)
        rule[(n, F)] = "B"; continue
    rule[(n, F)] = "LEFT"

say("range", NMIN, NMAX, "pairs:", len(pairs), " orders:", len(set(n for n, F in pairs)))
say("rules:", dict(Counter(rule.values())))
for (n, F), x in sorted(rule.items()):
    if x in ("LEFT", "B"):
        r = n // ORDER[F]
        say(x, n, F, "r=%d" % r, "star=%s" % star(LAM[F]), "LB*Pi=%s" % (Pi(primes_of(n)) * LB.get(F, 0)), info.get((n, F), ""))
for F, (v, d) in sorted(SPLIT.items()):
    say("SPLIT", F, v, d if d is None or isinstance(d, str) else (d["S0"], str(d["c0"]), d["Sk"], [str(c) for c in d["ck"]], str(d["gamma"]), d["J"]))
open(HERE + "census_%d_%d.out" % (NMIN, NMAX), "w").write("\n".join(out) + "\n")
pickle.dump((rule, info, {F: (str(v[0]), v[1] if v[1] is None or isinstance(v[1], str) else None) for F, v in SPLIT.items()}),
            open(HERE + "census_%d_%d.pkl" % (NMIN, NMAX), "wb"))
