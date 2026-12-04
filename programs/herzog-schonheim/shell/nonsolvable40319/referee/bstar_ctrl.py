# Control: on S5 x S3 (bs7.log), plain index-DFS (bstar.method_A, no reduction, no family bound) vs bstar3.solve_E.
import sys
sys.argv = [sys.argv[0]]
from bstar import setup, method_A, check_clique, OWN
import bstar3
n, cls, inc, V, E = setup("bs7.log", 0)
a, Sa = method_A(cls, inc, V)
e, Se, nodes, nv, nf = bstar3.solve_E(cls, inc, V)
check_clique(cls, inc, E, Sa, a); check_clique(cls, inc, E, Se, e)
s = "control S5xS3: classes=%d INC=%d method_A=%s solve_E=%s agree=%s" % (len(cls), len(inc) // 2, a, e, a == e)
print(s)
open(OWN + "bstar_ctrl.out", "w").write(s + "\n")
