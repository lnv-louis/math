# Second source for the T10 labels (n <= 40000):
#  (a) crit2: an independent plain-set evaluation of Crit for r with <= 60 up-sets;
#  (b) for F = A5, Theorem 11 with the LP-certified constants c(A5, r0) of MIXED.md section 3: c * sigma(m)/m < 1.
import re, glob
from common2 import *
LAM, SRC, MX, ZS = load_lam()
CA5 = {6: Fr(263, 360), 12: Fr(559, 720), 24: Fr(1151, 1440), 36: Fr(1783, 2160), 72: Fr(3671, 4320),
       144: Fr(7447, 8640), 216: Fr(11231, 12960), 30: Fr(719, 900), 60: Fr(509, 600), 120: Fr(3143, 3600),
       300: Fr(15529, 18000), 180: Fr(3241, 3600), 240: Fr(85, 96), 270: Fr(7001, 8100), 288: Fr(14999, 17280),
       324: Fr(16471, 19440), 384: Fr(18911, 23040)}

def crit2(lam, r):
    ups = [U for U in upsets(r)]
    LA = [l for l in lam if l == 5]; LB = [l for l in lam if l % 6 == 0 and l % 5 != 0]
    LC = [l for l in lam if l not in LA and l not in LB]
    pi = {U: Fr(sum(phi(r // g) for g in U), r) for U in ups}
    best = Fr(0)
    for U in ups:
        if not U: continue
        subs = [X for X in ups if X <= U]
        CU = set(l * g for l in LC for g in U)
        for A in subs:
            SA = CU | set(5 * g for g in A) if LA else CU
            for B in subs:
                Sh = SA | set(l * g for l in LB for g in B)
                v = sum(Fr(1, e) for e in Sh) / max(pi[U], pi[A] + pi[B])
                if v > best: best = v
    return best

rows = []
for f in sorted(glob.glob(HERE + "t10_*.out")):
    if "range=40001" in f or "ctrl" in f or "count" in f: continue
    for line in open(f):
        m = re.match(r"T10 n=(\d+) F=(\S+) r=(\d+) upsets=(\d+) R=(\S+) .*Crit=True", line)
        if m: rows.append((int(m.group(1)), m.group(2), int(m.group(3)), int(m.group(4)), Fr(m.group(5))))
rows = sorted(set(rows))
out = []
for n, F, r, nu, R in rows:
    s = "n=%d F=%s r=%d upsets=%d R=%s" % (n, F, r, nu, R)
    srcs = []
    if nu <= 60:
        R2 = crit2(LAM[F], r)
        srcs.append("crit2=%s %s" % (R2, "AGREE" if R2 == R else "DISAGREE"))
    if F == "60#1":
        m = r
        for p in (2, 3, 5):
            while m % p == 0: m //= p
        r0 = r // m
        if r0 in CA5:
            v = CA5[r0] * Fr(sigma(m), m)
            srcs.append("T11LP c(A5,%d)*sigma(%d)/%d=%s %s%s" % (r0, m, m, v, "<1" if v < 1 else ">=1", " =R" if v == R else ""))
    s += " | " + ("; ".join(srcs) if srcs else "SINGLE SOURCE")
    out.append(s); print(s, flush=True)
out.append("pairs %d, second source %d, single %d" % (len(rows), sum(1 for x in out if "SINGLE" not in x), sum(1 for x in out if "SINGLE" in x)))
print(out[-1])
open(HERE + "t10x.out", "w").write("\n".join(out) + "\n")
