# Cross-check of T11S closures: brute-force Crit (Theorem 10, Lean) where the up-set count is <= CAP.
# Also checks R <= c_S * sigma(m)/m (Lemma 12 consistency). argv: part index, number of parts.
import pickle, sys, io, contextlib
from common import *
with contextlib.redirect_stdout(io.StringIO()):
    import t10
    import part2
k, K = int(sys.argv[1]), int(sys.argv[2])
CAP = 175
LAM = load_lam()
rule = pickle.load(open(HERE + "part2.pkl", "rb"))
t11 = sorted(p for p, x in rule.items() if x == "T11S")
mine = t11[k::K]
out, done, skipped, fails, worst = [], 0, 0, [], Fr(0)
for n, F in mine:
    r = n // int(F.split("#")[0])
    nu = len(t10.upsets(r))
    if nu > CAP:
        skipped += 1; continue
    R = t10.crit(LAM[F], r)[0]
    m = r
    for p in (2, 3, 5):
        while m % p == 0: m //= p
    S = [p for p in (2, 3, 5) if (r // m) % p == 0]
    bound = part2.cS(LAM[F], S) * Fr(sigma(m), m)
    ok = R < 1 and R <= bound
    done += 1; worst = max(worst, R)
    if not ok: fails.append((n, F, str(R), str(bound)))
    out.append("n=%d F=%s r=%d R=%s bound=%s ok=%s" % (n, F, r, R, bound, ok))
out.append("part %d/%d: T11S pairs %d, Crit brute-forced %d, skipped (upsets>%d) %d, maxR=%s, fails=%s" % (
    k, K, len(mine), done, CAP, skipped, worst, fails))
print(out[-1])
open(HERE + "t11x_%d.out" % k, "w").write("\n".join(out) + "\n")
