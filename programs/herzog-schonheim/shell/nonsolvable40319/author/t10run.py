# Exact Crit(F, r) of MIXED.md Theorem 10 (any Lambda: A = {5}, B = 5-free multiples of 6, C = rest) on LEFT pairs.
# Usage: python3 -B t10run.py ctrl | python3 -B t10run.py count | python3 -B t10run.py n1 n2 ...  [chunk k K]
import sys, pickle
from common2 import *

LAM, SRC, MX, ZS = load_lam()
args = sys.argv[1:]
rng = "20001_40000"
if args and args[0].startswith("range="):
    rng = args[0][6:]; args = args[1:]
rule, info, _ = pickle.load(open(HERE + "census_%s.pkl" % rng, "rb"))
left = sorted(p for p, x in rule.items() if x == "LEFT")
chunk = None
if "chunk" in args:
    i = args.index("chunk"); chunk = (int(args[i + 1]), int(args[i + 2])); args = args[:i]
out = []
def say(s):
    print(s, flush=True); out.append(s)

if args == ["ctrl"]:
    for F, r, exp in [("60#1", 14, "71/105"), ("360#1", 28, "57/70"), ("120#1", 42, "559/630"), ("60#1", 42, "263/315"),
                      ("60#1", 252, None), ("960#1", 7, None)]:
        R, arg = crit(LAM[F], r)
        say("control R(%s,%d)=%s expected %s match=%s arg=%s" % (F, r, R, exp, (R == Fr(exp)) if exp else "-", arg))
elif args == ["count"]:
    for n, F in left:
        r = n // int(F.split("#")[0])
        say("count n=%d F=%s r=%d upsets=%d" % (n, F, r, len(upsets(r))))
else:
    ns = [int(a) for a in args]
    for n, F in left:
        if n not in ns: continue
        r = n // int(F.split("#")[0])
        ups = upsets(r)
        mine = None
        if (len(ups) > 400) != bool(chunk):
            continue   # heavy pairs only in chunk mode, light pairs only in plain mode
        if chunk:
            k, K = chunk
            mine = set([U for U in ups if U][k::K])   # U restricted to this chunk; A, B range over all up-sets <= U
        R, arg = crit(LAM[F], r, ups, mine)
        say("T10 n=%d F=%s r=%d upsets=%d R=%s (%.4f) Crit=%s arg=%s%s" % (
            n, F, r, len(ups), R, float(R), R < 1, arg, "" if not chunk else " chunk=%d/%d" % chunk))
tag = "_".join(sys.argv[1:])
open(HERE + "t10_%s.out" % tag, "w").write("\n".join(out) + "\n")
