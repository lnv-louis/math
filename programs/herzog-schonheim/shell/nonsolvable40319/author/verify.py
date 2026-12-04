# Second implementation for S1, T6 and SPLIT labels of census_20001_40000 (and 40001_60000 if asked).
# GP and Lemma X here are the referee-style recursion (set partitions x permutations), written separately from
# common2.GP; gamma is recomputed at element level; Lemma J hypotheses re-checked from integers.
import sys, pickle
from fractions import Fraction as Fr
from math import gcd
from itertools import permutations, combinations
from functools import lru_cache
import common2
from common2 import load_lam, primes_of, Pi, minimal, HERE, split_search

rng = sys.argv[1] if len(sys.argv) > 1 else "20001_40000"
LAM, SRC, MX, ZS = load_lam()
rule, info, _ = pickle.load(open(HERE + "census_%s.pkl" % rng, "rb"))
out = []
def say(*a):
    s = " ".join(str(x) for x in a); out.append(s); print(s, flush=True)

def lcm(a, b): return a * b // gcd(a, b)
def setparts(lst):
    if not lst:
        yield []; return
    first, rest = lst[0], lst[1:]
    for p in setparts(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p
def gcdl(S):
    g = 0
    for s in S: g = gcd(g, s)
    return g
@lru_cache(maxsize=None)
def GP2(S):
    S = frozenset(S)
    if 1 in S: return Fr(1)
    prod = Fr(1)
    for s in S: prod *= 1 - Fr(1, s)
    best = 1 - prod
    g = gcdl(S)
    if g != 1: best = min(best, Fr(1, g) * GP2(frozenset(s // g for s in S)))
    if len(S) >= 2:
        for p in setparts(sorted(S)):
            if len(p) < 2: continue
            for op in permutations(p):
                val, prev = Fr(0), []
                for B in op:
                    gb = gcdl(B)
                    kap = Fr(1) if not prev else 1 - max(Fr(gb, lcm(gb, t)) for t in prev)
                    val += Fr(1, gb) * GP2(frozenset(s // gb for s in B)) * kap
                    prev += list(B)
                best = min(best, val)
    return best
def LX2(S, S0):
    best = None
    for p in setparts(sorted(S)):
        for op in permutations(p):
            val, prev = Fr(0), list(S0)
            for B in op:
                gb = gcdl(B)
                kap = Fr(1) if not prev else 1 - max(Fr(gb, lcm(gb, t)) for t in prev)
                val += Fr(1, gb) * GP2(frozenset(s // gb for s in B)) * kap
                prev += list(B)
            best = val if best is None else min(best, val)
    return best
def mins(S): return sorted(s for s in set(S) if not any(t != s and s % t == 0 for t in S))

def verify_cert(F):
    lam = LAM[F]
    v, d = split_search(lam)
    part, zero = d["part"], d["zero"]
    supp = lambda x: frozenset(primes_of(x))
    mem = [sorted(x for x in lam if supp(x) in set(b)) for b in part]
    flat = [x for m in mem for x in m]
    assert sorted(flat) == sorted(lam) and len(flat) == len(set(flat)), "classes do not partition Lambda"
    S0 = mins(mem[zero]) if zero is not None else []
    cls = [j for j in range(len(part)) if j != zero]
    Sk = [mins(mem[j]) for j in cls]
    assert [tuple(s) for s in Sk] == [tuple(s) for s in d["Sk"]] and tuple(S0) == tuple(d["S0"]), "Sigma mismatch"
    c0 = GP2(frozenset(S0)) if S0 else Fr(0)
    ck = [min(LX2(s, S0), GP2(frozenset(s))) if S0 else GP2(frozenset(s)) for s in Sk]
    if d["J"]:
        b, c, t, delta = d["J"]
        ka = [i for i in range(len(Sk)) if Sk[i] == [b]][0]; kb = [i for i in range(len(Sk)) if Sk[i] == [c]][0]
        we = Fr(gcd(t, gcd(b, c)), t)
        assert t in S0 and 0 <= delta <= (1 - we) * Fr(1, lcm(b, c)), "Lemma J hypotheses"
        c0 += delta
        ck[ka] = (1 - we) * Fr(1, b) - delta; ck[kb] = (1 - we) * Fr(1, c) - delta
        assert ck[ka] >= 0 and ck[kb] >= 0
    # element-level gamma
    best = Fr(0)
    K = len(cls)
    for r in range(1, K + 1):
        for S in combinations(range(K), r):
            def bt(i, chosen):
                if i == len(S): return True
                for x in mem[cls[S[i]]]:
                    if all(gcd(x, y) > 1 for y in chosen) and bt(i + 1, chosen + [x]): return True
                return False
            if bt(0, []): best = max(best, sum(ck[k] for k in S))
    return c0 + best, v, d["J"] is not None

checked, bad = {}, []
cnt = {"S1": 0, "T6": 0, "SPLIT": 0}
for (n, F), x in sorted(rule.items()):
    P = primes_of(n)
    lam = LAM[F]
    if x == "S1":
        cnt["S1"] += 1
        if not GP2(frozenset(mins(lam))) * Pi(P) <= 1: bad.append((n, F, "S1"))
    elif x == "T6":
        cnt["T6"] += 1
        ok = set(P) <= {2, 3, 5} and all(l == 5 or any(l % q == 0 for q in (6, 10, 15)) for l in lam)
        if not ok: bad.append((n, F, "T6"))
    elif x == "SPLIT":
        cnt["SPLIT"] += 1
        if F not in checked: checked[F] = verify_cert(F)
        val, mine, J = checked[F]
        if not (val == mine and Pi(P) * val <= 1): bad.append((n, F, "SPLIT", str(val), str(mine)))
say("range", rng, "rechecked:", cnt, "failures:", bad)
say("SPLIT cores rechecked:", len(checked), " with Lemma J:", sorted(F for F in checked if checked[F][2]),
    " values:", sorted(set(str(v[0]) for v in checked.values())))
say("cores with Lambda from superset(maxidx):", sorted(set(F for (n, F), x in rule.items() if SRC[F].startswith("superset"))),
    "their rules:", sorted(set(x for (n, F), x in rule.items() if SRC[F].startswith("superset"))))
open(HERE + "verify_%s.out" % rng, "w").write("\n".join(out) + "\n")
