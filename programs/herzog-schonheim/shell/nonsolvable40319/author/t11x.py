# Second source for T11S labels: brute-force Crit (Theorem 10) where the up-set count is <= CAP, and the
# Lemma 12 consistency R <= c_S * sigma(m)/m. Usage: python3 -B t11x.py RANGE k K
import sys, pickle
from common2 import *
rng, k, K = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
CAP = 175
LAM, SRC, MX, ZS = load_lam()
rule, info, _ = pickle.load(open(HERE + "census_%s.pkl" % rng, "rb"))
mine = sorted(p for p, x in rule.items() if x == "T11S")[k::K]
out, done, skipped, fails, worst = [], 0, 0, [], Fr(0)
UPS = {}
for n, F in mine:
    r = n // int(F.split("#")[0])
    if r not in UPS: UPS[r] = upsets(r)
    if len(UPS[r]) > CAP:
        skipped += 1; continue
    R = crit(LAM[F], r, UPS[r])[0]
    m = r
    for p in (2, 3, 5):
        while m % p == 0: m //= p
    S = [p for p in (2, 3, 5) if (r // m) % p == 0]
    bound = cS(LAM[F], S) * Fr(sigma(m), m)
    ok = R < 1 and R <= bound
    done += 1; worst = max(worst, R)
    if not ok: fails.append((n, F, str(R), str(bound)))
    out.append("n=%d F=%s r=%d R=%s bound=%s ok=%s" % (n, F, r, R, bound, ok))
out.append("range %s part %d/%d: T11S pairs %d, Crit brute-forced %d, skipped (upsets>%d) %d, maxR=%s, fails=%s" % (
    rng, k, K, len(mine), done, CAP, skipped, worst, fails))
print(out[-1])
open(HERE + "t11x_%s_%d.out" % (rng, k), "w").write("\n".join(out) + "\n")
