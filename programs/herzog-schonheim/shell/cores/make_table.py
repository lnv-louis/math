"""Write table.yaml from idx.log, perf.log (via consts.py / mixed.py)."""
import re
from fractions import Fraction as Fr
from consts import GP, Pi, chain, dens, minimal, parse, primes_of
from mixed import table as cs_table

COVERS = {  # perfect central extensions in perf.log (order: name); larger ones by Lemma C
    60: [(120, "SL(2,5)")], 168: [(336, "SL(2,7)")], 360: [(720, "SL(2,9)"), (1080, "3.A6"), (2160, "6.A6")],
    660: [(1320, "SL(2,11)")], 1092: [(2184, "SL(2,13)")], 2448: [(4896, "SL(2,17)")],
    2520: [(5040, "2.A7"), (7560, "3.A7"), (15120, "6.A7")], 3420: [(6840, "SL(2,19)")],
    6072: [(12144, "SL(2,23)")], 7800: [(15600, "SL(2,25)")], 9828: [(19656, "SL(2,27)")],
}
BEYOND = {12180: "SL(2,29)", 14880: "SL(2,31)", 20160: None}
NAMES = {"PSL(3,2)": "PSL(2,7)"}

perf = {}
for m in re.finditer(r"P (\d+) (\d+) Z=(\d+) top=(\d+) max=\[([^\]]*)\]", open("perf.log").read()):
    n, i = int(m.group(1)), int(m.group(2))
    mx = [int(x) for x in m.group(5).replace(" ", "").split(",") if x]
    perf.setdefault(n, []).append(minimal(mx))


def q(x):
    return '"%s"' % x


out = ["# Columns: n=|F|; P=primes(|F|); Pi=prod p/(p-1) over P; M=minimal proper indices of F; c=GP(M) (Lemma GP); cPi=c*Pi; chainPi=product-chain constant*Pi; low=dens(M)*Pi (no single-class constant is lower); cert=Lemma GP certificate; sigma_thr=Corollary S2 threshold; covers=perfect central covers. 'uniform' = cPi <= 1; the theorem needs Pi_{primes(|G|)}*c <= 1, so no extra prime in |G/F| when cPi=1 (A5, A6).",
       "# Shell theorem (CORES.md, Theorem S) for every nonabelian simple F of order <= 20160 (GAP",
       "# AllSmallNonabelianSimpleGroups: 20 groups). c = proved single-class constant (Lemma GP);",
       "# verdict uniform: c*Pi <= 1, so every part of a distinct-index coset partition contains F, for every",
       "# solvable Q = G/F with primes(|Q|) in primes(|F|). lower = dens(M)*Pi (full configuration).",
       "# sigma_thr: also settled when r = r0*m, gcd(m,|F|)=1, sigma(m)/m < sigma_thr (Corollary S2).",
       "rows:"]
for n, name, idx, mx in parse("idx.log"):
    nm = NAMES.get(name, name)
    M = minimal(idx)
    ps = primes_of(n)
    P = Pi(ps)
    g, cert = GP(tuple(M))
    d = dens(M)
    csmax = max(r[1] for r in cs_table(idx, ps))
    if nm == "A5":
        verdict, const, cert2, cP = "uniform (class split, Theorem 6)", "c0=2/15 cA=1/10 cB=2/15", \
            "Sigma0={10,15}, A={5}, B={6}; 5 _|_ 6 so gamma=2/15", Fr(1)
        thr = "none (c*Pi=1)"
    else:
        verdict = "uniform" if g * P < 1 else "uniform (=1, strictness step)"
        const, cert2, cP = str(g), cert, g * P
        thr = "%.4f" % float(1 / csmax) if csmax < 1 else "none (c*Pi=1)"
    covers = [c for c in COVERS.get(n, [])]
    cov = ", ".join("%s %s" % (c[1], "M-match" if M in perf.get(c[0], []) else "?") for c in covers)
    if nm == "A5":
        cov = "SL(2,5) via SHELL.md (*) and Theorem 6 (not Lemma C)"
    low = "1 sharp (Lemma 3')" if nm == "A5" else "%s%s" % (d * P, " exact" if d == g else "")
    row = ('  - {F: %s, n: %d, P: %s, Pi: %s, M: %s, verdict: %s, c: %s, cPi: %s, chainPi: %.4f, low: %s, '
           'cert: %s, sigma_thr: %s%s}') % (
        q(nm), n, ps, q(P), M, q(verdict), q(const), q(cP), float(chain(M) * P), q(low), q(cert2), q(thr),
        (", covers: " + q(cov)) if cov else "")
    out.append(row)
out.append("covers_note: \"M-match = GAP perf.log gives the same M; verdict then by Lemma C. Larger covers by Lemma C only:"
           " SL(2,29), SL(2,31), 2.A8, all covers of PSL(3,4). Trivial multiplier: PSL(2,8), PSL(2,16), PSL(3,3), PSU(3,3), M11.\"")
open("table.yaml", "w").write("\n".join(out) + "\n")
print("\n".join(out))
