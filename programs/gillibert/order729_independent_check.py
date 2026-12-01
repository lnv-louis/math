#!/usr/bin/env python3
"""Independent stdlib-only checker for order-729 portable records.

usage: python3 order729_independent_check.py [bundle] [--jobs N] [--details FILE]
(the bundle defaults to order729_portable.jsonl.gz next to this script)

A second implementation, written from the mathematical statement (prefix
saturation, coset block lifts, lift rows; see CLASS_TWO.md and
PRIME_SIXTH_HIGHER_CLASS.md) and sharing no code with
order729_portable_check.py.  Endpoint sets here allow every inner lift with
any join signs, so they contain those of order729_census.py; a listed profile
is accepted for an ordering when its endpoints lie in that ordering's set.

Per record:
  G1 gens are permutations of 0..728; point 0 is the identity; the group they
     generate acts regularly (checked by full associativity of the induced
     product against generators) -> group of order 729 on the points.
  G2 nilpotency class recomputed; must equal stated class and be >= 3.
Per row (H, c, rule):
  R1 H is a subgroup (closed, contains 0), |H| in {9,27,81}, not normal.
  R2 c not in H and <H,c> = G.
  R3 rule index9 -> |H| = 81; rule class_two_quotient -> |H| in {9,27} and
     gamma_3(G) <= H; rule sweeps -> |H| in {9,27}.
  R4 (sweeps) for EVERY irredundant ordered generating sequence (a_1..a_m) of H
     let E be the set of endpoints of all identity-starting block paths
     (all inner lifts, any join signs) that are prefix-saturating for it.
     Require E nonempty and some listed profile with ends subset of E whose
     word is a lift: length [G:H]-1, letters in range, starts g_1=1,
     g_{l+1}=g_l*d*c^(+-1), left cosets g_l H pairwise distinct.
     Every listed word is also replayed on its own ends.
"""
import argparse, gzip, json, sys
from pathlib import Path
from collections import Counter
from multiprocessing import Pool

ALPHABET = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
N = 729


class Bad(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Bad(msg)


def build_table(gens):
    need(isinstance(gens, list) and 1 <= len(gens) <= 6, "bad gens")
    for s in gens:
        need(isinstance(s, list) and len(s) == N and all(type(v) is int for v in s)
             and sorted(s) == list(range(N)), "generator is not a permutation")
    # R[y] = right multiplication by y, as a tuple: R[y][x] = x*y
    R = [None] * N
    R[0] = tuple(range(N))
    todo = [0]
    for y in todo:
        for s in gens:
            z = s[y]
            if R[z] is None:
                Ry = R[y]
                R[z] = tuple(s[v] for v in Ry)
                todo.append(z)
    need(all(r is not None for r in R), "not transitive")
    # closure / associativity: (x*y)*s == x*(y*s) for all x, y, s
    for y in range(N):
        Ry = R[y]
        need(Ry[0] == y, "0 is not identity")
        for s in gens:
            need(tuple(s[v] for v in Ry) == R[s[y]], "not regular / not associative")
    # table[x][y] = x*y
    table = [tuple(R[y][x] for y in range(N)) for x in range(N)]
    inv = [row.index(0) for row in table]
    for x in range(N):
        need(table[inv[x]][x] == 0, "inverse")
    return table, inv


def closure(table, seeds):
    S = {0}
    gens = []
    for g in seeds:
        if g in S:
            continue
        gens.append(g)
        todo = list(S)
        for x in todo:
            for s in gens:
                z = table[x][s]
                if z not in S:
                    S.add(z)
                    todo.append(z)
    return frozenset(S)


def normal_closure(table, inv, seeds, ggens):
    H = closure(table, seeds)
    while True:
        new = [table[table[inv[g]][x]][g] for x in H for g in ggens]
        new = [y for y in new if y not in H]
        if not new:
            return H
        H = closure(table, list(H) + new)


def min_gens(table):
    S, gens = frozenset({0}), []
    for x in range(1, N):
        if x not in S:
            gens.append(x)
            S = closure(table, gens)
    return gens


def lower_central(table, inv, ggens):
    comm = lambda a, b: table[table[table[inv[a]][inv[b]]][a]][b]
    series = [frozenset(range(N))]
    while len(series[-1]) > 1:
        nxt = normal_closure(table, inv, {comm(x, g) for x in series[-1] for g in ggens}, ggens)
        need(len(nxt) < len(series[-1]), "not nilpotent")
        series.append(nxt)
    return series


def invariants(table, inv, lcs):
    def order(x):
        k, y = 1, x
        while y:
            y = table[y][x]; k += 1
        return k
    ords = Counter(order(x) for x in range(N))
    center = [x for x in range(N) if all(table[x][y] == table[y][x] for y in range(N))]
    # class sizes
    seen, csizes = set(), Counter()
    for x in range(N):
        if x not in seen:
            cl = {table[table[inv[g]][x]][g] for g in range(N)}
            seen |= cl
            csizes[len(cl)] += 1
    # Frattini = G' G^3
    phi = closure(table, list(lcs[1]) + [table[table[x][x]][x] for x in range(N)])
    # second centre order
    Z = set(center)
    comm = lambda a, b: table[table[table[inv[a]][inv[b]]][a]][b]
    Z2 = sum(1 for x in range(N) if all(comm(x, y) in Z for y in range(N)))
    cube = len({table[table[x][x]][x] for x in range(N)})
    return (tuple(len(s) for s in lcs), tuple(sorted(ords.items())), len(center), Z2,
            len(phi), tuple(sorted(csizes.items())), cube)


def endpoint_states(table, inv, H):
    """All (H, E) final states over irredundant ordered generating sequences."""
    Hs = frozenset(H)
    start = set()
    for a in H:
        if a:
            start.add((closure(table, [a]), frozenset({a, inv[a]})))
    by_size = {}
    for st in start:
        by_size.setdefault(len(st[0]), set()).add(st)
    final = set()
    for size in (3, 9, 27):
        for K, E in list(by_size.get(size, ())):
            if K == Hs:
                final.add(E)
                continue
            for b in H:
                if b in K:
                    continue
                K2 = closure(table, list(K) + [b])
                q = len(K2) // len(K)
                lab = {}
                for x in K2:
                    if x not in lab:
                        i = len(set(lab.values()))
                        for k in K:
                            lab[table[x][k]] = i
                joins = (b, inv[b])
                full = (1 << q) - 1
                memo = {}

                def visit(x, seen):
                    key = (x, seen)
                    r = memo.get(key)
                    if r is not None:
                        return r
                    if seen == full:
                        r = frozenset(table[x][d] for d in E)
                    else:
                        acc = set()
                        for d in E:
                            xd = table[x][d]
                            for j in joins:
                                y = table[xd][j]
                                bit = 1 << lab[y]
                                if not seen & bit:
                                    acc |= visit(y, seen | bit)
                        r = frozenset(acc)
                    memo[key] = r
                    return r

                E2 = visit(0, 1 << lab[0])
                by_size.setdefault(len(K2), set()).add((K2, E2))
    return final


def replay(table, inv, label, ncos, ends, c, word):
    need(isinstance(word, str) and len(word) == ncos - 1, "word length")
    cs = (c, inv[c])
    x, used = 0, {label[0]}
    for ch in word:
        i = ALPHABET.find(ch)
        need(i >= 0, "bad letter")
        d, s = divmod(i, 2)
        need(d < len(ends), "letter out of range")
        x = table[table[x][ends[d]]][cs[s]]
        need(label[x] not in used, "repeated coset")
        used.add(label[x])
    need(len(used) == ncos, "incomplete")


def check_record(line):
    try:
        rec = json.loads(line)
    except Exception as e:
        return None, False, "json: %s" % e, None
    gid = rec.get("id")
    try:
        table, inv = build_table(rec.get("gens"))
        ggens = min_gens(table)
        lcs = lower_central(table, inv, ggens)
        cl = len(lcs) - 1
        need(cl == rec.get("class"), "stated class wrong")
        need(cl >= 3, "class < 3")
        gamma3 = lcs[2]
        rows = rec.get("rows")
        need(isinstance(rows, list), "rows missing")
        st = Counter()
        st["rows"] = len(rows)
        seen_rows = set()
        exact = True
        for row in rows:
            H, c, rule = row["H"], row["c"], row["rule"]
            need(isinstance(H, list) and all(type(v) is int and 0 <= v < N for v in H), "H entries")
            Hs = frozenset(H)
            need(len(Hs) == len(H) and 0 in Hs, "H duplicates / no identity")
            need(len(H) in (9, 27, 81), "H order")
            need(all(table[a][b] in Hs for a in H for b in H), "H not closed")
            need(any(table[table[inv[g]][h]][g] not in Hs for g in ggens for h in H), "H normal")
            need(type(c) is int and 0 <= c < N and c not in Hs, "c in H")
            need(len(closure(table, list(H) + [c])) == N, "<H,c> != G")
            key = (Hs, frozenset({c, inv[c]}))
            need(key not in seen_rows, "duplicate row")
            seen_rows.add(key)
            if rule == "index9":
                need(len(H) == 81, "index9 with wrong order")
                st["index9"] += 1
            elif rule == "class_two_quotient":
                need(len(H) in (9, 27) and gamma3 <= Hs, "class-two rule not applicable")
                st["class_two_quotient"] += 1
            elif rule == "sweeps":
                need(len(H) in (9, 27), "sweeps with wrong order")
                ncos = N // len(H)
                label = [None] * N
                k = 0
                for x in range(N):
                    if label[x] is None:
                        for h in H:
                            label[table[x][h]] = k
                        k += 1
                need(k == ncos, "coset count")
                profs = row["profiles"]
                listed = []
                for p in profs:
                    ends = p["ends"]
                    need(isinstance(ends, list) and ends and all(e in Hs for e in ends)
                         and len(set(ends)) == len(ends), "ends")
                    replay(table, inv, label, ncos, ends, c, p["word"])
                    listed.append(frozenset(ends))
                    st["words"] += 1
                mine = endpoint_states(table, inv, H)
                need(mine, "no generating sequences")
                for E in mine:
                    need(E, "empty endpoint set")
                    need(any(L <= E for L in listed), "an ordering has no listed profile")
                if set(listed) != mine:
                    exact = False
                    st["rows_listed_ne_maximal"] += 1
                st["extra_listed"] += sum(1 for L in listed if not any(L <= E for E in mine))
                st["sweeps"] += 1
                st["sweeps_index%d" % ncos] += 1
            else:
                need(False, "unknown rule")
        return gid, True, dict(st, cls=cl, source=rec.get("source"), exact=exact), invariants(table, inv, lcs)
    except Bad as e:
        return gid, False, str(e), None
    except (KeyError, TypeError, IndexError, ValueError) as e:
        return gid, False, "malformed: %r" % (e,), None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("bundle", nargs="?", default=str(Path(__file__).with_name("order729_portable.jsonl.gz")))
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--details", help="write per-group statistics and invariants as JSON lines")
    a = ap.parse_args()
    out = a.details
    with gzip.open(a.bundle, "rt") as f:
        lines = [l for l in f if l.strip()]
    with Pool(a.jobs) as pool:
        res = pool.map(check_record, lines, chunksize=1)
    tot = Counter()
    ok_ids, bad = [], []
    for gid, ok, info, invs in res:
        if ok:
            ok_ids.append(gid)
            for k, v in info.items():
                if isinstance(v, int) and k not in ("cls",):
                    tot[k] += v
            tot["class%d" % info["cls"]] += 1
            tot["src_%s" % info["source"]] += 1
            tot["zero_sweep_groups"] += (info.get("sweeps", 0) == 0)
        else:
            bad.append((gid, info))
    print(len(ok_ids), "pass,", len(bad), "fail;", dict(sorted(tot.items())))
    print("dup ids:", len(ok_ids) + len(bad) - len({g for g, *_ in res}))
    print("passed ids:", " ".join(map(str, sorted(ok_ids))))
    for gid, info in bad:
        print("FAIL", gid, info)
    if out:
        with open(out, "w") as f:
            for gid, ok, info, invs in res:
                f.write(json.dumps([gid, ok, info, invs]) + "\n")
    sys.exit(1 if bad or len(ok_ids) != len(set(ok_ids)) else 0)


if __name__ == "__main__":
    main()
