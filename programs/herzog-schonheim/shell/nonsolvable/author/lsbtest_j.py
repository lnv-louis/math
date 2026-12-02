"""Random LSB falsification for every CERT shape in certs.yaml (the deliverable), including Lemma J certificates.
Exact weights (lsbtest.W_many: box sum with closed-form tail).  Run: python3 -B lsbtest_j.py [seed] [trials]
Negative controls (must FAIL): NC1 all constants x19/20; NC3 (Lemma J shapes) over-trade: delta doubled
(c0 + delta, c_k - delta, c_j - delta once more), i.e. beyond the delta_max = (1-w(e))/lcm(b,c) that the proof allows.
"""
import os
import sys
from fractions import Fraction as Fr

import yaml

import lsbtest
from lsbtest import lsb_trials
from split import HERE, primes_of

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 27416
TRIALS = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
lsbtest.rnd.seed(seed)

doc = yaml.safe_load(open(os.path.join(HERE, "certs.yaml")))
shapes = {}
for g in doc["groups"]:
    if not g["status"].startswith("CERT"):
        continue
    cl = g["classes"]
    key = (tuple(cl[0]["Sigma"]), cl[0]["c"], tuple((tuple(c["Sigma"]), c["c"]) for c in cl[1:]))
    J = g.get("lemma_J")
    shapes.setdefault(key, dict(Fs=[], J=J, pair=J["pair"] if J else None))["Fs"].append(g["id"])

print("seed %d trials %d" % (seed, TRIALS))
allok = True
for (S0, c0, cls), info in sorted(shapes.items(), key=lambda kv: kv[1]["Fs"][0]):
    c0 = Fr(c0)
    Sk = [list(s) for s, _ in cls]
    ck = [Fr(c) for _, c in cls]
    P = sorted(set(p for s in list(S0) + [x for S in Sk for x in S] for p in primes_of(s)) | {2, 3, 5, 7})
    v, mx, _ = lsb_trials(S0, Sk, c0, ck, P, TRIALS)
    allok &= v == 0
    tag = "CERT+J" if info["J"] else "CERT"
    print("%s Sigma0=%s c0=%s classes=%s ck=%s F=%s: violations %d, max ratio %s"
          % (tag, list(S0), c0, Sk, [str(c) for c in ck], info["Fs"], v, mx))
    v1, mx1, _ = lsb_trials(S0, Sk, c0 * Fr(19, 20), [c * Fr(19, 20) for c in ck], P, 400)
    line = "   NC1 (x19/20): violations %d/400 max ratio %.4f" % (v1, float(mx1))
    if info["J"]:
        d = Fr(info["J"]["delta"])
        k, j = info["pair"][0] - 1, info["pair"][1] - 1
        ck3 = list(ck)
        ck3[k] -= d
        ck3[j] -= d
        v3, mx3, _ = lsb_trials(S0, Sk, c0 + d, ck3, P, 400)
        line += " ; NC3 (delta doubled): violations %d/400 max ratio %.4f" % (v3, float(mx3))
    print(line)
# generic Lemma J: random b, c, t (Sigma_0 = {t}), full trade delta = delta_max, 4 up-set draws each
from math import gcd, lcm  # noqa: E402
pool = [2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 30, 35]
rnd = lsbtest.rnd
viol, mx, n = 0, Fr(0), 0
for _ in range(TRIALS // 4):
    b, c, t = rnd.choice(pool), rnd.choice(pool), rnd.choice(pool)
    if b == c:
        continue
    n += 1
    we = Fr(gcd(t, gcd(b, c)), t)
    A, d = 1 - we, (1 - we) / lcm(b, c)
    v, m, _ = lsb_trials((t,), [[b], [c]], Fr(1, t) + d, [A / b - d, A / c - d], [2, 3, 5, 7], 4)
    viol += v
    mx = max(mx, m)
allok &= viol == 0
print("LEMMA J generic: %d random (b,c,t) x 4 draws, delta = delta_max: violations %d, max ratio %s" % (n, viol, mx))
print("ALL CERT SHAPES AND LEMMA J: %s" % ("PASS" if allok else "FAIL"))
