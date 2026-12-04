# Informational: Crit at n = 40320 for the LEFT pairs with small r (shows that the census rules fail there).
from common_ref import *
import census as C
import t10run as T
out = []
for F, r in [("960#1", 42), ("960#2", 42), ("1920#1", 21), ("1920#6", 21), ("10080#1", 4), ("20160#1", 2), ("20160#2", 2), ("20160#3", 2)]:
    R = T.crit(C.LAM[F], r)[0]
    s = "n=40320 F=%s r=%d R=%s (%.4f) Crit=%s" % (F, r, R, float(R), R < 1)
    print(s, flush=True); out.append(s)
open(OWN + "t10_40320.out", "w").write("\n".join(out) + "\n")
