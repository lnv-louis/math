#!/usr/bin/env python3
"""Row completeness of the portable order-729 records, without GAP.

usage: python3 order729_completeness.py [bundle] [--ids 5,307] [--jobs N] [--autos N]
(the bundle defaults to order729_portable.jsonl.gz next to this script)

For a group G (rebuilt from the record's permutation generators):
  * enumerate ALL subgroups of order 3, 9, 27, 81 (every subgroup of order 3^(k+1)
    of a 3-group contains a normal subgroup of index 3, so extending each subgroup
    K by elements x of N_G(K) with x^3 in K reaches all of them);
  * required pairs: (H, c) with H nonnormal of order 9/27/81 and c outside
    H*Phi(G), where [G:H Phi(G)] = 3 (equivalently <H,c> = G), modulo c ~ c^-1;
  * find automorphisms of G by randomized search (each verified as a bijective
    homomorphism), add inner ones, and merge the pairs under them.  The classes
    REFINE the true Aut(G)-orbits, so if every class contains a row of the
    record, every required pair is Aut(G)-equivalent to a row: complete.
    A class without a row is inconclusive (possibly too few automorphisms);
    such a group is retried once with six times as many.

Not checked here: the words (see the two checkers), and that the group is the
SmallGroup named by the record's id.
"""
import argparse, gzip, json, random, sys, time
from multiprocessing import Pool
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from order729_independent_check import build_table, closure, lower_central, N


def analyse(args):
    line, nauto, seed = args
    rec = json.loads(line)
    gid = rec["id"]
    t0 = time.time()
    table, inv = build_table(rec["gens"])
    cube = [table[table[x][x]][x] for x in range(N)]
    allg = list(range(N))
    # derived subgroup, Frattini
    comm = lambda a, b: table[table[table[inv[a]][inv[b]]][a]][b]
    # generators avoiding Phi: first get G' via any generating set
    g0 = []
    S = frozenset({0})
    for x in range(1, N):
        if x not in S:
            g0.append(x); S = closure(table, g0)
    lcs = lower_central(table, inv, g0)
    phi = closure(table, list(lcs[1]) + cube)
    d = {243: 1, 81: 2, 27: 3, 9: 4, 3: 5, 1: 6}[len(phi)]
    gens, S = [], phi
    for x in range(1, N):
        if x not in S:
            gens.append(x); S = closure(table, list(S) + [x])
    assert len(gens) == d and len(closure(table, gens)) == N

    def order(x):
        k, y = 1, x
        while y:
            y = table[y][x]; k += 1
        return k
    ordr = [order(x) for x in range(N)]
    cent = [sum(1 for y in range(N) if table[x][y] == table[y][x]) for x in range(N)]
    fp = [(ordr[x], cent[x], ordr[cube[x]], cent[cube[x]]) for x in range(N)]

    # ---- all subgroups of order 3..81 as frozensets
    levels = {1: {frozenset({0})}}
    for size in (3, 9, 27, 81):
        new = set()
        for K in levels[size // 3]:
            Kl = list(K)
            for x in range(1, N):
                if x in K or cube[x] not in K:
                    continue
                xi = inv[x]
                if all(table[table[xi][k]][x] in K for k in Kl):
                    x2 = table[x][x]
                    new.add(frozenset(Kl + [table[k][x] for k in Kl] + [table[k][x2] for k in Kl]))
        levels[size] = new
    nsub = {s: len(levels[s]) for s in (3, 9, 27, 81)}
    qual = []
    for size in (9, 27, 81):
        for H in levels[size]:
            if all(table[table[inv[g]][h]][g] in H for g in gens for h in H):
                continue
            if len(closure(table, list(H) + list(phi))) != 243:
                continue
            qual.append(H)
    hidx = {H: i for i, H in enumerate(qual)}
    hphi = [closure(table, list(H) + list(phi)) for H in qual]

    # ---- automorphisms
    autos = []
    for g in gens:
        gi = inv[g]
        autos.append([table[table[gi][x]][g] for x in range(N)])
    rng = random.Random(seed)
    cand = [[y for y in range(N) if y not in phi and fp[y] == fp[g]] for g in gens]

    def partial(ys):
        k = len(ys)
        ph = {0: 0}
        todo = [0]
        for x in todo:
            px = ph[x]
            for j in range(k):
                z = table[x][gens[j]]
                w = table[px][ys[j]]
                pz = ph.get(z)
                if pz is None:
                    ph[z] = w; todo.append(z)
                elif pz != w:
                    return None
        if len(set(ph.values())) != len(ph):
            return None
        return ph

    budget = [0]

    def dfs(ys):
        if budget[0] <= 0:
            return None
        i = len(ys)
        if i == d:
            ph = partial(ys)
            if ph is not None and len(ph) == N:
                return [ph[x] for x in range(N)]
            return None
        c = cand[i][:]
        rng.shuffle(c)
        for y in c:
            budget[0] -= 1
            if budget[0] <= 0:
                return None
            ph = partial(ys + [y])
            if ph is None:
                continue
            if i + 1 == d:
                if len(ph) == N:
                    return [ph[x] for x in range(N)]
                continue
            r = dfs(ys + [y])
            if r is not None:
                return r
        return None

    found = 0
    tries = 0
    while found < nauto and tries < 40 * nauto:
        tries += 1
        budget[0] = 200000
        a = dfs([])
        if a is not None:
            # full verification: bijective homomorphism
            assert sorted(a) == allg
            assert all(a[table[x][g]] == table[a[x]][a[g]] for x in range(N) for g in gens)
            autos.append(a); found += 1

    # ---- union-find on pairs (H index, c)
    parent = list(range(len(qual) * N))

    def find(x):
        r = x
        while parent[r] != r:
            r = parent[r]
        while parent[x] != r:
            parent[x], x = r, parent[x]
        return r

    nodes = []
    for i, H in enumerate(qual):
        base = i * N
        for c in range(N):
            if c not in hphi[i]:
                nodes.append(base + c)
                a, b = find(base + c), find(base + inv[c])
                if a != b:
                    parent[a] = b
    for a in autos:
        for i, H in enumerate(qual):
            j = hidx[frozenset(a[h] for h in H)]
            bi, bj = i * N, j * N
            hp = hphi[i]
            for c in range(N):
                if c not in hp:
                    x, y = find(bi + c), find(bj + a[c])
                    if x != y:
                        parent[x] = y
    roots = {find(x) for x in nodes}
    rowroots = set()
    bad_rows = 0
    for row in rec["rows"]:
        H = frozenset(row["H"])
        if H not in hidx or row["c"] in hphi[hidx[H]]:
            bad_rows += 1
            continue
        rowroots.add(find(hidx[H] * N + row["c"]))
    # H-level classes
    hroots = {}
    for x in nodes:
        hroots.setdefault(find(x), x // N)
    missing = roots - rowroots
    miss_by_order = {}
    for r in missing:
        o = len(qual[hroots[r]])
        miss_by_order[o] = miss_by_order.get(o, 0) + 1
    return dict(id=gid, cls=len(lcs) - 1, source=rec.get("source"), rank=d, nsub=nsub,
                qualifying_H=len(qual), pairs=len(nodes) // 2, autos_found=found, tries=tries,
                classes=len(roots), rows=len(rec["rows"]), distinct_row_classes=len(rowroots),
                bad_rows=bad_rows, classes_without_row=len(missing), missing_by_order=miss_by_order,
                secs=round(time.time() - t0, 1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("bundle", nargs="?", default=str(Path(__file__).with_name("order729_portable.jsonl.gz")))
    ap.add_argument("--ids", help="comma-separated record ids (default: all)")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--autos", type=int, default=10, help="automorphisms to search for per group")
    a = ap.parse_args()
    ids = set(map(int, a.ids.split(","))) if a.ids else None
    with gzip.open(a.bundle, "rt") as f:
        lines = [l for l in f if l.strip() and (ids is None or json.loads(l)["id"] in ids)]
    done, retry = {}, []
    with Pool(a.jobs) as pool:
        for r, line in zip(pool.imap(analyse, [(l, a.autos, 12345) for l in lines]), lines):
            if r["classes_without_row"] and not r["bad_rows"]:
                retry.append(line)
            else:
                done[r["id"]] = r
        for r in pool.imap(analyse, [(l, 6 * a.autos, 54321) for l in retry]):
            done[r["id"]] = r
    bad = []
    for gid in sorted(done):
        r = done[gid]
        ok = not r["classes_without_row"] and not r["bad_rows"]
        if not ok:
            bad.append(gid)
        print(json.dumps(r), flush=True)
    print(f"{len(done) - len(bad)} groups complete, {len(bad)} not shown complete; "
          f"rows {sum(r['rows'] for r in done.values())}, classes {sum(r['classes'] for r in done.values())}, "
          f"required pairs {sum(r['pairs'] for r in done.values())}; retried with more automorphisms: {len(retry)}")
    if bad:
        print("not shown complete:", " ".join(map(str, bad)))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
