"""F13: semantic propagation and local weight certificates.

Independent of check_tight_trace_up.py: it does not read the CNF.  It propagates the
definitions directly (full row, no singleton, cube literals, union closure,
transposition lex-leaders in increasing row order, half-frequency counting),
then looks for a point set V and weights w refuting the cube by the F13
tight-trace lemma:

  B = rows inside V known present, A = rows inside V known absent.
  (i)  every nonempty union-closed K on V with K v B inside K has
       val_w(K) = sum_{S in K} (2 w(S) - w(V)) >= 0;
  (ii) every such K with B inside K and K disjoint from A has val_w(K) > 0.

Weights come from the C enumerator (gcc -O2 -o check_tight_trace_types
check_tight_trace_types.c); check_tight_trace_verify.py re-checks them
with different code.

Usage: python3 -B check_tight_trace_local.py OUT.json [UP.json]
"""
import itertools
import json
import os
import subprocess
import sys

W = 9
R = 1 << W
POP = [bin(s).count("1") for s in range(R)]


def rows_of_size(k):
    return [sum(1 << i for i in c) for c in itertools.combinations(range(W), k)]


def all_cubes():
    pairs, triples, quads = rows_of_size(2), rows_of_size(3), rows_of_size(4)
    out = []
    for j, p in enumerate(pairs):
        out.append(([p], pairs[:j]))
    for j, t in enumerate(triples):
        out.append(([t], pairs + triples[:j]))
    for j, q in enumerate(quads):
        out.append(([q], pairs + triples + quads[:j]))
    out.append(([], pairs + triples + quads))
    return out


LEX = [
    [(s, s ^ (1 << i) ^ (1 << j)) for s in range(R) if s >> i & 1 and not s >> j & 1]
    for i in range(W)
    for j in range(i + 1, W)
]


def propagate(pos, neg):
    """Return (val, conflict).  val[s] in {True, False, None}."""
    val = [None] * R
    val[R - 1] = True
    for i in range(W):
        val[1 << i] = False
    for s in pos:
        val[s] = True
    for s in neg:
        val[s] = False
    changed = True
    while changed:
        changed = False
        present = [s for s in range(R) if val[s] is True]
        for a in present:
            for b in present:
                u = a | b
                if val[u] is None:
                    val[u] = True
                    changed = True
                elif val[u] is False:
                    return val, "union"
        present = [s for s in range(R) if val[s] is True]
        for u in range(R):
            if val[u] is not False:
                continue
            for a in present:
                if a & u != a:
                    continue
                rest = u & ~a
                sub = a
                while True:
                    b = rest | sub
                    if val[b] is None:
                        val[b] = False
                        changed = True
                    elif val[b] is True:
                        return val, "union"
                    if sub == 0:
                        break
                    sub = (sub - 1) & a
        for seq in LEX:
            for s, t in seq:
                if val[s] is not None and val[s] == val[t]:
                    continue
                if val[s] is True:
                    if val[t] is False:
                        return val, "lex"
                    if val[t] is None:
                        val[t] = True
                        changed = True
                elif val[t] is False and val[s] is None:
                    val[s] = False
                    changed = True
                break
        tight = []
        for i in range(W):
            with_i = sum(1 for s in range(R) if s >> i & 1 and val[s] is True)
            without = sum(1 for s in range(R) if not s >> i & 1 and val[s] is not False)
            if with_i > without:
                return val, f"count point {i}: {with_i} > {without}"
            if with_i == without:
                tight.append(i)
        for i in tight:
            for s in range(R):
                if val[s] is None:
                    val[s] = not (s >> i & 1)
                    changed = True
    return val, None


def certificate(m, B, A, cap=20_000_000):
    """Weights from the C enumerator, or None."""
    here = os.path.dirname(os.path.abspath(__file__))
    cmd = [os.path.join(here, "check_tight_trace_types"), str(m), str(cap), *map(str, B), "--", *map(str, A)]
    run = subprocess.run(cmd, capture_output=True, text=True)
    if run.returncode != 0 or run.stdout.strip() == "none":
        return None
    return [int(x) for x in run.stdout.split()]


def local(val, V):
    pts = [i for i in range(W) if V >> i & 1]

    def loc(s):
        return sum(1 << j for j, i in enumerate(pts) if s >> i & 1)

    inside = [s for s in range(R) if s & ~V == 0]
    B = sorted(loc(s) for s in inside if val[s] is True)
    A = sorted(loc(s) for s in inside if val[s] is False)
    return pts, B, A


def main():
    verified = {int(line[1:]) for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "f12_verified_cubes.txt"))}
    up = json.load(open(sys.argv[2])) if len(sys.argv) > 2 else None
    cache = {}
    out = {}
    for k, (pos, neg) in enumerate(all_cubes()):
        if k in verified:
            continue
        name = f"c{k:03}"
        val, conflict = propagate(pos, neg)
        rec = {"conflict": conflict}
        if up is not None and not conflict and not up[name]["conflict"]:
            mine_p = {s for s in range(R) if val[s] is True}
            mine_a = {s for s in range(R) if val[s] is False}
            rec["agree_with_up"] = mine_p == set(up[name]["present"]) and mine_a == set(up[name]["absent"])
        if not conflict:
            for size in (4, 5):
                for V in rows_of_size(size):
                    pts, B, A = local(val, V)
                    if len([b for b in B if b]) < 2:
                        continue
                    key = (size, tuple(B), tuple(A))
                    if key not in cache:
                        cache[key] = certificate(size, B, A)
                    if cache[key]:
                        rec["certificate"] = {
                            "points": pts,
                            "weights": cache[key],
                            "present": B,
                            "absent": A,
                        }
                        break
                if "certificate" in rec:
                    break
        out[name] = rec
        print(name, json.dumps(rec), flush=True)
    json.dump(out, open(sys.argv[1], "w"), indent=0)
    dead_count = [k for k, r in out.items() if r["conflict"]]
    dead_cert = [k for k, r in out.items() if "certificate" in r]
    print("counting/propagation:", dead_count)
    print("tight-trace certificate:", dead_cert)


if __name__ == "__main__":
    main()
