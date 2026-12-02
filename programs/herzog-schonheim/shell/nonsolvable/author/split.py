"""Class-split certificates for Theorem S (shell/CORES.md; Lean ShellGen.shell_general).

Exact Fractions only.  Run: python3 -B split.py  (writes certs.yaml, prints split.log to stdout).

Rules for the LSB constants (lemma.md):
  (i)   c = GP(Sigma)                      Lemma GP, own recursion (cross-checked with cores/consts.py)
  (ii)  c = PEEL(Sigma ; Sigma_0)          cross-class peel (lemma.md Lemma X): ordered blocks of Sigma_k,
        block b gets kappa_b = 1 - max_t g_b/lcm(g_b,t), t over Sigma_0 and the earlier blocks of the SAME class.
  (iii) union bound across classes: W(K) <= W(K_0) + sum_k W(K_k minus K_0).
gamma = max sum_{k in S} c_k over class sets S with pairwise non-coprime representatives (exact, all S).
Search: every set partition of the prime supports present in Lambda(F) into classes, any block (or none) = class 0.
"""
import os
import re
import sys
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm

HERE = os.path.dirname(os.path.abspath(__file__))
CENSUS = os.path.join(os.path.dirname(HERE), "census")
LOGS = [os.path.join(CENSUS, "lattice_a.log"), os.path.join(CENSUS, "lattice_b.log")] + \
       [os.path.join(HERE, "lat%d.log" % i) for i in (1, 2, 3, 4)]


# ---------------------------------------------------------------- arithmetic
def primes_of(n):
    ps, p = [], 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ps.append(n)
    return ps


def supp(n):
    return frozenset(primes_of(n))


def Pi(ps):
    x = Fr(1)
    for p in ps:
        x *= Fr(p, p - 1)
    return x


def minimal(xs):
    xs = sorted(set(xs))
    return tuple(x for x in xs if not any(y != x and x % y == 0 for y in xs))


def gcd_all(xs):
    g = 0
    for x in xs:
        g = gcd(g, x)
    return g


def dens(ms):
    """Density of the union of mZ (exact, by counting residues mod the lcm)."""
    ms = minimal(ms)
    if not ms:
        return Fr(0)
    L = lcm(*ms)
    return Fr(sum(1 for x in range(L) if any(x % m == 0 for m in ms)), L)


def ordered_partitions(items):
    items = tuple(items)
    if not items:
        yield ()
        return
    n = len(items)
    for mask in range(1, 1 << n):
        first = tuple(items[i] for i in range(n) if mask >> i & 1)
        rest = tuple(items[i] for i in range(n) if not mask >> i & 1)
        for tail in ordered_partitions(rest):
            yield (first,) + tail


def set_partitions(items):
    items = list(items)
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]


# ---------------------------------------------------------------- Lemma GP (rule i)
@lru_cache(maxsize=None)
def GP(shifts):
    """Lemma GP (a)-(d).  shifts: sorted tuple of integers (integer s <-> vector v(s); 1 = zero shift).
    Returns (constant, certificate)."""
    shifts = minimal(shifts)
    if not shifts:
        return Fr(0), "empty"
    if 1 in shifts:
        return Fr(1), "0"
    prod = Fr(1)
    for s in shifts:
        prod *= 1 - Fr(1, s)
    best = (1 - prod, "chain{%s}" % ",".join(map(str, shifts)))          # (b)
    g = gcd_all(shifts)
    if g > 1:                                                            # (d)
        b, c = GP(tuple(s // g for s in shifts))
        if Fr(1, g) * b < best[0]:
            best = (Fr(1, g) * b, "%d*%s" % (g, c))
    if len(shifts) >= 2:                                                 # (c)
        for part in ordered_partitions(shifts):
            if len(part) < 2:
                continue
            v, cert = _blocks(part, ())
            if v < best[0]:
                best = (v, cert)
    return best


def _blocks(part, pre):
    """Sum over ordered blocks of w(g_b) GP(B_b/g_b) kappa_b, kappa_b from pre + earlier blocks."""
    tot, cert, seen = Fr(0), [], list(pre)
    for blk in part:
        gb = gcd_all(blk)
        inner, ic = GP(tuple(s // gb for s in blk))
        tag = str(gb) if ic == "0" else "%d*%s" % (gb, ic)
        if seen:
            m = min(lcm(gb, t) // gb for t in seen)         # w(max(g,t)-g) = g/lcm(g,t) = 1/m
            tot += Fr(1, gb) * inner * (1 - Fr(1, m))
            tag += "(1-1/%d)" % m
        else:
            tot += Fr(1, gb) * inner
        cert.append(tag)
        seen.extend(blk)
    return tot, "[" + " | ".join(cert) + "]"


# ---------------------------------------------------------------- cross-class peel (rule ii)
@lru_cache(maxsize=None)
def PEEL(shifts, pre):
    """Best of rule (i) GP(shifts) and rule (ii): ordered blocks of shifts, each discounted against
    pre (= Sigma_0 of the generic class) and the earlier blocks of the same class."""
    shifts = minimal(shifts)
    if not shifts:
        return Fr(0), "empty", "-"
    g0, c0 = GP(shifts)
    best = (g0, c0, "i")
    if pre:
        for part in ordered_partitions(shifts):
            v, cert = _blocks(part, pre)
            if v < best[0]:
                best = (v, cert + " vs Sigma_0", "ii")
    return best


# ---------------------------------------------------------------- gamma
def gamma(classes, consts):
    """classes: list of member lists (classes 1..K); consts: list of c_k.  Exact max over all S."""
    sups = [sorted(set(supp(x) for x in cl), key=sorted) for cl in classes]
    K = len(classes)
    best, arg = Fr(0), ()

    def ok(S):
        def bt(i, chosen):
            if i == len(S):
                return True
            for s in sups[S[i]]:
                if all(s & t for t in chosen):
                    if bt(i + 1, chosen + [s]):
                        return True
            return False
        return bt(0, [])

    for r in range(1, K + 1):
        for S in combinations(range(K), r):
            v = sum(consts[k] for k in S)
            if v > best and ok(S):
                best, arg = v, S
    return best, arg


# ---------------------------------------------------------------- lower bound (any LSB)
def lower_bound(Lam):
    """L(F) = max dens(T) over pairwise non-coprime T subset of Lambda.  Valid for every Theorem S certificate:
    take U = E_k = N^P for the classes meeting T.  Families of supports, maximal ones only."""
    sups = sorted(set(supp(x) for x in Lam), key=lambda s: (len(s), sorted(s)))
    best, arg = Fr(0), None

    def rec(i, chosen):
        nonlocal best, arg
        if i == len(sups):
            # maximal?
            if any(all(s & t for t in chosen) for s in sups if s not in chosen):
                return
            T = [x for x in Lam if supp(x) in chosen]
            d = dens(T)
            if d > best:
                best, arg = d, minimal(T)
            return
        s = sups[i]
        if all(s & t for t in chosen):
            rec(i + 1, chosen + [s])
        rec(i + 1, chosen)

    rec(0, [])
    return best, arg


# ---------------------------------------------------------------- one split
def evaluate(Lam, blocks, zero):
    """blocks: list of lists of supports; zero: index of the class-0 block or None."""
    members = [[x for x in Lam if supp(x) in set(b)] for b in blocks]
    L0 = members[zero] if zero is not None else []
    S0 = minimal(L0)
    c0, cert0 = GP(S0) if S0 else (Fr(0), "empty")
    cls, cs, info = [], [], []
    for j, mem in enumerate(members):
        if j == zero:
            continue
        Sk = minimal(mem)
        ck, cert, rule = PEEL(Sk, S0)
        cls.append(mem)
        cs.append(ck)
        info.append((Sk, ck, cert, rule, sorted(sorted(s) for s in blocks[j])))
    g, arg = gamma(cls, cs)
    return c0 + g, dict(L0=L0, S0=S0, c0=c0, cert0=cert0, classes=cls, info=info, gamma=g, gamma_S=arg)


def search(Lam):
    atoms = sorted(set(supp(x) for x in Lam), key=lambda s: (len(s), sorted(s)))
    best = None
    for part in set_partitions(atoms):
        for zero in [None] + list(range(len(part))):
            v, d = evaluate(Lam, part, zero)
            if best is None or v < best[0]:
                best = (v, d, part, zero)
    # canonical form: a class with c_k = 0 has every member a multiple of some Sigma_0 element
    # (each block had kappa = 0), so merge it into class 0; Sigma_0 is unchanged and gamma cannot grow.
    v, d, part, zero = best
    if zero is not None:
        rest = [j for j in range(len(part)) if j != zero]
        nz = [rest[k] for k, inf in enumerate(d["info"]) if inf[1] == 0]
        if nz:
            merged = list(part[zero]) + [s for j in nz for s in part[j]]
            part2 = [merged] + [part[j] for j in rest if j not in nz]
            v2, d2 = evaluate(Lam, part2, 0)
            assert v2 == v and d2["S0"] == d["S0"], (v, v2)
            best = (v2, d2, part2, 0)
    return best


# ---------------------------------------------------------------- data
def load_lattices():
    lat = {}
    for path in LOGS:
        txt = open(path).read()
        assert "DONE" in txt, path
        for m in re.finditer(r"^L (\d+) (\d+) classes=\d+ ms=\d+ idx=\[([^\]]*)\]", txt, re.M):
            n, i = int(m.group(1)), int(m.group(2))
            lat["%d#%d" % (n, i)] = [int(x) for x in m.group(3).replace(" ", "").split(",") if x]
    return lat


def load_open():
    txt = open(os.path.join(CENSUS, "census.yaml")).read()
    out = []
    for m in re.finditer(r'^  - \{n: (\d+), F: "([^"]+)", name: "([^"]+)", r: (\d+), cPi_n: "([^"]+)", rule: OPEN, why: "([^"]*)"',
                         txt, re.M):
        out.append(dict(n=int(m.group(1)), F=m.group(2), name=m.group(3), r=int(m.group(4)), why=m.group(6)))
    return out


def theorem6_check():
    """Reproduce Theorem 6 (A5, P={2,3,5}) exactly with this code: must give Pi(c0+gamma) = 1."""
    Lam = [5, 6, 10, 12, 15, 20, 30, 60]
    S0 = minimal([10, 15, 20, 30, 60])
    c0 = GP(S0)[0]
    c1 = PEEL((5,), S0)[0]
    c2 = PEEL(minimal([6, 12]), S0)[0]
    g, _ = gamma([[5], [6, 12]], [c1, c2])
    assert S0 == (10, 15) and c0 == Fr(2, 15) and c1 == Fr(1, 10) and c2 == Fr(2, 15), (S0, c0, c1, c2)
    assert g == Fr(2, 15) and Pi([2, 3, 5]) * (c0 + g) == 1
    best = search(Lam)
    return c0, c1, c2, g, best[0]


def crosscheck_consts():
    sys.path.insert(0, os.path.join(HERE, "..", "..", "cores"))
    import consts  # noqa: E402
    import random
    rnd = random.Random(274)
    sets = [(5, 6), (7, 8), (6, 10, 15), (8, 15, 28, 35), (28, 351, 378, 819), (5, 6, 16), (5, 6, 81)]
    for _ in range(300):
        k = rnd.randint(1, 4)
        sets.append(tuple(sorted(set(rnd.choice([2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 21, 25, 27, 30, 35])
                                     for _ in range(k)))))
    bad = 0
    for s in sets:
        s = minimal(s)
        if GP(s)[0] != consts.GP(tuple(s))[0]:
            bad += 1
    return len(sets), bad


if __name__ == "__main__":
    c0, c1, c2, g, sv = theorem6_check()
    print("THEOREM 6 reproduced: c0=%s c1=%s c2=%s gamma=%s Pi*(c0+gamma)=%s ; search on Lambda(A5) best=%s"
          % (c0, c1, c2, g, Pi([2, 3, 5]) * (c0 + g), sv))
    n, bad = crosscheck_consts()
    print("GP vs cores/consts.py: %d sets, %d mismatches" % (n, bad))
    assert bad == 0
    lat = load_lattices()
    opens = load_open()
    Fs = sorted(set(o["F"] for o in opens), key=lambda f: tuple(map(int, f.split("#"))))
    names = {o["F"]: o["name"] for o in opens}
    res = {}
    for F in Fs:
        if F not in lat:
            print("NO LATTICE", F)
            continue
        Lam = lat[F]
        ps = primes_of(int(F.split("#")[0]))
        L, T = lower_bound(Lam)
        if Pi(ps) * L > 1:
            res[F] = (Lam, ps, L, T, None)
            print("%-8s %-40s P(F)=%s L=%s (T=%s) Pi(F)*L=%s > 1: no Theorem S certificate for any P"
                  % (F, names[F], ps, L, list(T), Pi(ps) * L))
            continue
        best = search(Lam)
        res[F] = (Lam, ps, L, T, best)
        v = best[0]
        print("%-8s %-40s P(F)=%s L=%s (T=%s) best c0+gamma=%s Pi(F)*best=%s %s"
              % (F, names[F], ps, L, list(T), v, Pi(ps) * v, "OK" if Pi(ps) * v <= 1 else "NO"))
    import pickle
    pickle.dump((res, opens, names), open(os.path.join(HERE, "split.pkl"), "wb"))
