# Part 1: Theorem B rows. Own GAP data (part1.log, lat*.log). Two s implementations.
import re
from common import *

LAM = load_lam()
out = []
def say(*a):
    s = " ".join(str(x) for x in a); out.append(s); print(s)

AUT = {}
LG = {}
for line in open(HERE + "part1.log"):
    m = re.match(r"AUT (\d+) (\d+) \|Aut\|=(\d+)", line)
    if m: AUT["%s#%s" % (m.group(1), m.group(2))] = int(m.group(3))
    m = re.match(r"LG (\d+) (\d+) (\d+) n=(\d+) .*idx=\[(.*)\]", line)
    if m: LG[("%s#%s" % (m.group(1), m.group(2)), int(m.group(3)))] = sorted(int(x) for x in m.group(5).split(","))

def both(L):
    a, arg = s_value(L)
    b = s_value_elem(L)
    assert a == b, (a, b)
    return a, arg

# DP rows
for (F, p), L in sorted(LG.items(), key=lambda x: (x[0][1], x[0][0])):
    lamF = LAM[F]
    formula = sorted(set(lamF) | set(p * x for x in lamF + [1]))
    a = AUT[F]
    s, arg = both(L)
    say("DP %s x C%d: |F|=%d p|F|=%s |Aut|=%d p|Aut|=%s formula==GAP:%s s=%s 1-s=%s best_supports=%s" % (
        F, p, int(F.split("#")[0]), int(F.split("#")[0]) % p == 0, a, a % p == 0, formula == L, s, 1 - s,
        sorted(tuple(sorted(k)) for k in arg)))

# r = 1 rows
for F in ["10080#1", "14520#1"]:
    s, arg = both(LAM[F])
    say("R1 %s: |Lambda|=%d s=%s 1-s=%s best=%s" % (F, len(LAM[F]), s, 1 - s, sorted(tuple(sorted(k)) for k in arg)))

# 13440 superset rows
for F in ["960#1", "960#2"]:
    L0 = LG[(F, 7)]
    sup = sorted(set(L0) | set(2 * x for x in L0))
    s, arg = both(sup)
    s0, _ = both(L0)
    say("13440 %s: Lambda(G0)=Lambda(F x C7) s(G0)=%s; s(Lambda(G0) u 2Lambda(G0))=%s 1-s=%s best=%s" % (
        F, s0, s, 1 - s, sorted(tuple(sorted(k)) for k in arg)))
    # also with 2 itself (sanity: shows why I2 is needed)
    s2, _ = both(sup + [2])
    say("13440 %s: with index 2 included s=%s" % (F, s2))

# certs.yaml Lambda comparison (data only)
txt = open(HERE + "../../nonsolvable/data/certs.yaml").read()
for m in re.finditer(r'- id: "([^"]+)"\n    name: "[^"]*"\n    P_F: \[.*?\]\n    Lambda: \[(.*?)\]', txt):
    F = m.group(1); L = sorted(int(x) for x in m.group(2).split(","))
    if F in LAM and L != LAM[F]: say("CERTS LAMBDA MISMATCH", F)
say("certs Lambda compared")
open(HERE + "part1.out", "w").write("\n".join(out) + "\n")
