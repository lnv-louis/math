"""Write certs.yaml and tally.log from split.pkl (made by split.py).  Run: python3 -B report.py"""
import os
import pickle
from fractions import Fraction as Fr

from split import HERE, Pi, primes_of, supp, minimal

res, opens, names = pickle.load(open(os.path.join(HERE, "split.pkl"), "rb"))
HI = 20000
# Lemma J (joint.py) is used only for F whose open pairs the rules (i)-(iii) split does not all close.
JPATH = os.path.join(HERE, "joint.pkl")
if os.path.exists(JPATH):
    resJ = pickle.load(open(JPATH, "rb"))[0]
    for F, (Lam, ps, L, T, best) in list(res.items()):
        if best is None:
            continue
        if any(Pi(primes_of(o["n"])) * best[0] > 1 for o in opens if o["F"] == F):
            res[F] = resJ[F]


def fs(x):
    return '"%s"' % x


def sup_str(blocks):
    return "supports " + ", ".join("{" + ",".join(map(str, b)) + "}" for b in blocks)


def rule_str(cert, rule):
    if rule == "i":
        return "(i) Lemma GP: %s" % cert
    if rule == "ii":
        return "(ii) cross-class peel: %s" % cert
    if rule == "J":
        return "(J) joint peel: %s" % cert
    return "-"


closed, still = [], []
for o in opens:
    F, n = o["F"], o["n"]
    P = primes_of(n)
    r = res.get(F)
    ok = False
    if r and r[4] is not None:
        v = r[4][0]
        ok = Pi(P) * v <= 1
    o["P"] = P
    (closed if ok else still).append(o)

out = open(os.path.join(HERE, "certs.yaml"), "w")
w = out.write
w("# Class-split certificates for Theorem S (CORES.md; Lean ShellGen.shell_general), split.py + report.py.\n")
w("# Lambda(F) = all proper subgroup indices (GAP full lattice: census/lattice_*.log, split/lat*.log).\n")
w("# Classes are unions of prime supports; Sigma_k = minimal elements of Lambda_k; Pi over P = primes(n).\n")
w("# Rules: (i) Lemma GP; (ii) cross-class peel (lemma.md Lemma X), discount only vs Sigma_0 and earlier\n")
w("# blocks of the same class; (iii) union bound across classes.  gamma exact over all class sets S.\n")
w("# (J) Lemma J (lemma.md): one pair of one-shift classes peeled jointly; c0 = GP(Sigma_0) + delta, pair constants\n")
w("# (1-w(e))/b - delta, (1-w(e))/c - delta (joint.py); used only for F not closed by (i)-(iii).  gamma unchanged (gcd).\n")
w("# L = max dens(T), T pairwise non-coprime in Lambda: lower bound on c0+gamma for EVERY LSB (lemma.md Lemma LB).\n")
w("# closes: Pi_P*(c0+gamma) <= 1 needs Pi_P <= Pi_max = 1/(c0+gamma).\n")
w("groups:\n")
for F in sorted(res, key=lambda f: tuple(map(int, f.split("#")))):
    Lam, ps, L, T, best = res[F]
    w("  - id: %s\n    name: %s\n    P_F: %s\n    Lambda: %s\n" % (fs(F), fs(names[F]), ps, sorted(Lam)))
    w("    L: %s\n    L_T: %s\n" % (fs(L), list(T)))
    if best is None:
        w("    status: IMPOSSIBLE  # Pi_{P(F)}*L = %s > 1: no Theorem S certificate for any P (Lemma LB)\n" % (Pi(ps) * L))
        w("    closes: []\n")
        continue
    v, d, part, zero = best
    w("    c0_plus_gamma: %s\n    Pi_max: %s\n    Pi_PF_times: %s\n" % (fs(v), fs(1 / v), fs(Pi(ps) * v)))
    w("    status: %s\n" % ("CERT" if Pi(ps) * v <= 1 else
                            "NONE  # best support-level split misses by %s at P(F); not a certificate" % (Pi(ps) * v - 1)))
    w("    classes:\n")
    sup0 = [",".join(map(str, sorted(s))) for s in part[zero]] if zero is not None else []
    w("      - {k: 0, supports: %s, members: %s, Sigma: %s, c: %s, rule: %s}\n"
      % (["%s" % s for s in sup0], sorted(d["L0"]), list(d["S0"]), fs(d["c0"]), fs("(i) Lemma GP: " + d["cert0"])))
    for k, ((Sk, ck, cert, rule, blk), mem) in enumerate(zip(d["info"], d["classes"]), 1):
        w("      - {k: %d, supports: %s, members: %s, Sigma: %s, c: %s, rule: %s}\n"
          % (k, [",".join(map(str, b)) for b in blk], sorted(mem), list(Sk), fs(ck), fs(rule_str(cert, rule))))
    w("    gamma: {value: %s, S: %s}\n" % (fs(d["gamma"]), [k + 1 for k in d["gamma_S"]]))
    J = d.get("joint")
    if J:
        w("    lemma_J: {pair: [%d, %d], b: %d, c: %d, t: %d, w_e: %s, m: %d, delta: %s, delta_max: %s, c0_GP: %s}\n"
          % (J["k"] + 1, J["j"] + 1, J["b"], J["c"], J["t"], fs(J["we"]), J["m"], fs(J["delta"]), fs(J["dmax"]),
             fs(d["c0_GP"])))
    cl =[o for o in closed if o["F"] == F]
    w("    closes: [%s]\n" % ", ".join("{n: %d, r: %d, P: %s, PiPc: %s}" % (o["n"], o["r"], o["P"], fs(Pi(o["P"]) * v))
                                       for o in cl))
    left = [o for o in still if o["F"] == F]
    if left:
        w("    open_left: [%s]\n" % ", ".join("{n: %d, P: %s, PiPc: %s}" % (o["n"], o["P"], fs(Pi(o["P"]) * v)) for o in left))
out.close()

# tally
opens_n = sorted(set(o["n"] for o in still))
first = min(still, key=lambda o: o["n"]) if still else None
f0 = (first["n"], sorted("%s %s" % (o["F"], o["name"]) for o in still if o["n"] == first["n"])) if first else None
f5 = min((o["n"] for o in still if o["n"] > 5000), default=None)
from collections import Counter
byF = Counter(o["F"] for o in closed)
lines = []
lines.append("OPEN before: %d  closed by SPLIT: %d  OPEN left: %d" % (len(opens), len(closed), len(still)))
lines.append("closed by F: %s" % dict(sorted(byF.items(), key=lambda kv: tuple(map(int, kv[0].split("#"))))))
lines.append("largest clean N: %d" % ((f0[0] - 1) if f0 else HI))
lines.append("smallest OPEN: %s" % (f0,))
lines.append("smallest OPEN > 5000: n=%s F=%s" % (f5, sorted(set(o["F"] for o in still if o["n"] == f5))))
lines.append("OPEN left by F: %s" % dict(sorted(Counter(o["F"] for o in still).items(),
                                                key=lambda kv: tuple(map(int, kv[0].split("#"))))))
imp = [o for o in still if Pi(o["P"]) * res[o["F"]][2] > 1]
nof = [o for o in still if Pi(o["P"]) * res[o["F"]][2] <= 1]
nJ = [o for o in closed if res[o["F"]][4][1].get("joint")]
lines.append("closed by rule: %d by (i)-(iii); %d by Lemma J (%d A5 types, %d A6 types), all at Pi(c0+gamma) = 1: %s"
             % (len(closed) - len(nJ), len(nJ), sum(1 for o in nJ if "A5" in o["name"]),
                sum(1 for o in nJ if "A6" in o["name"]), all(Pi(o["P"]) * res[o["F"]][4][0] == 1 for o in nJ)))
lines.append("OPEN left, why: %d IMPOSSIBLE for every Theorem S certificate (Pi_P * L > 1, Lemma LB); "
             "%d with Pi_P * L <= 1 but no certificate from the support-level search with rules (i)-(iii) + Lemma J"
             % (len(imp), len(nof)))
lines.append("   impossible by F: %s" % dict(Counter(o["F"] for o in imp)))
lines.append("   not found (all at P={2,3,5}, 16 in Lambda): %s ; best Pi*(c0+gamma): %s"
             % (len(set(o["F"] for o in nof)),
                sorted(set(str(Pi(o["P"]) * res[o["F"]][4][0]) for o in nof))))
open(os.path.join(HERE, "tally.log"), "w").write("\n".join(lines) + "\n")
print("\n".join(lines))
