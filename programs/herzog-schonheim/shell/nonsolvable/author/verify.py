"""Independent re-check of certs.yaml (the deliverable), integers and Fractions only; does not import split.py.
Run: python3 -B verify.py
Checks per CERT group: classes partition Lambda; every member is a multiple of a shift of its class;
c_0 = dens(Sigma_0) (= GP for |Sigma_0| <= 2, CORES.md) and c_k = (1/s)(1 - max_t s/lcm(s,t)) for one-shift
classes (Lemma X, one block); gamma by brute force over representatives with gcd; c0 + gamma as stated;
every listed closure is an OPEN census pair with Pi_{primes(n)}(c0 + gamma) <= 1; and Lemma LB for IMPOSSIBLE groups.
"""
import os
import re
from fractions import Fraction as Fr
from itertools import combinations
from math import gcd, lcm

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
CENSUS = os.path.join(os.path.dirname(HERE), "census", "census.yaml")


def primes(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    return out + ([n] if n > 1 else [])


def Pi(ps):
    x = Fr(1)
    for p in ps:
        x *= Fr(p, p - 1)
    return x


def dens(ms):
    L = lcm(*ms)
    return Fr(sum(1 for x in range(L) if any(x % m == 0 for m in ms)), L)


def gamma_bf(classes, cs):
    best = Fr(0)
    K = len(classes)
    for r in range(1, K + 1):
        for S in combinations(range(K), r):
            def bt(i, chosen):
                if i == len(S):
                    return True
                return any(all(gcd(x, y) > 1 for y in chosen) and bt(i + 1, chosen + [x])
                           for x in classes[S[i]])
            if bt(0, []):
                best = max(best, sum(cs[k] for k in S))
    return best


opens = set()
for m in re.finditer(r'^  - \{n: (\d+), F: "([^"]+)".*rule: OPEN', open(CENSUS).read(), re.M):
    opens.add((int(m.group(1)), m.group(2)))

doc = yaml.safe_load(open(os.path.join(HERE, "certs.yaml")))
ncert, nclosed, fails, unchecked = 0, 0, [], []
for g in doc["groups"]:
    F, Lam = g["id"], g["Lambda"]
    if g["status"].startswith("IMPOSSIBLE"):
        T = g["L_T"]
        assert all(gcd(a, b) > 1 for a, b in combinations(T, 2)) and set(T) <= set(Lam)
        assert dens(T) == Fr(g["L"]) and Pi(primes(int(F.split("#")[0]))) * dens(T) > 1, F
        continue
    if not g["status"].startswith("CERT"):
        continue
    ncert += 1
    cl = g["classes"]
    allm = sorted(x for c in cl for x in c["members"])
    if allm != sorted(Lam):
        fails.append((F, "partition"))
    for c in cl:
        if not all(any(x % s == 0 for s in c["Sigma"]) for x in c["members"]):
            fails.append((F, "cover", c["k"]))
    S0 = cl[0]["Sigma"]
    c0 = Fr(cl[0]["c"])
    J = g.get("lemma_J")
    delta = Fr(J["delta"]) if J else Fr(0)
    if len(S0) <= 2:
        if c0 != dens(S0) + delta:
            fails.append((F, "c0"))
    else:
        unchecked.append((F, 0))
    if J:   # Lemma J: w(e) = gcd(t, gcd(b,c))/t, 0 <= delta <= (1-w(e))/lcm(b,c), t in Sigma_0
        b, c_, t = J["b"], J["c"], J["t"]
        we = Fr(gcd(t, gcd(b, c_)), t)
        kb, kc = cl[J["pair"][0]], cl[J["pair"][1]]
        if not (t in S0 and kb["Sigma"] == [b] and kc["Sigma"] == [c_] and 0 <= delta <= (1 - we) / lcm(b, c_)
                and Fr(kb["c"]) == (1 - we) / b - delta and Fr(kc["c"]) == (1 - we) / c_ - delta):
            fails.append((F, "lemmaJ"))
    pair = [J["pair"][0], J["pair"][1]] if J else []
    cs = []
    for c in cl[1:]:
        ck = Fr(c["c"])
        if c["k"] in pair:
            pass
        elif len(c["Sigma"]) == 1:
            s = c["Sigma"][0]
            want = Fr(1, s) * (1 - max(Fr(s, lcm(s, t)) for t in S0))
            if ck != want:
                fails.append((F, "c", c["k"], ck, want))
        else:
            unchecked.append((F, c["k"]))
        cs.append(ck)
    gm = gamma_bf([c["members"] for c in cl[1:]], cs)
    if gm != Fr(g["gamma"]["value"]) or c0 + gm != Fr(g["c0_plus_gamma"]):
        fails.append((F, "gamma", gm))
    for p in g["closes"]:
        n = p["n"]
        P = primes(n)
        nclosed += 1
        if (n, F) not in opens or P != p["P"] or Pi(P) * (c0 + gm) > 1 or n % int(F.split("#")[0]):
            fails.append((F, "close", n))
print("CERT groups %d, closed pairs %d, constants not independently rechecked: %s" % (ncert, nclosed, unchecked))
print("FAILURES: %s" % fails if fails else "VERIFY PASS: partition, cover, c0, c_k, gamma (gcd brute force), closures")
