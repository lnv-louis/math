# Run t10run.crit on LEFT pairs with up-set count in [lo, hi]; skip r = 1 and the B* pairs. argv: lo hi tag [k K]
import pickle, sys, time
from common_ref import *
import census as C
import t10run as T
lo, hi, tag = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
k, K = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
rule, info = pickle.load(open(OWN + "census_main.pkl", "rb"))
left = sorted(p for p, x in rule.items() if x == "LEFT")
out = []
for n, F in left:
    r = n // int(F.split("#")[0])
    nu = len(T.upsets(r))
    if not (lo <= nu <= hi): continue
    t = time.time()
    R, ntr, nu, arg = T.crit(C.LAM[F], r, k, K)
    s = "T10 n=%d F=%s r=%d chunk=%d/%d upsets=%d triples=%d R=%s (%.4f) Crit=%s star=%s sec=%.0f argmax U=%s A=%s B=%s" % (
        n, F, r, k, K, nu, ntr, R, float(R), R < 1, star(C.LAM[F]), time.time() - t, arg[0], arg[1], arg[2])
    print(s, flush=True); out.append(s)
    open(OWN + "t10_%s.out" % tag, "w").write("\n".join(out) + "\n")
