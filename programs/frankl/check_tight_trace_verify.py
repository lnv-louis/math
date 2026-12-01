"""F13 independent check of the cubes claimed refuted.

Input: UP.json from check_tight_trace_up.py (literals derived by unit
propagation on base(9)) and LOCAL.json from check_tight_trace_local.py
(claims).  For each
claimed cube this script accepts only one of:

* counting: check_tight_trace_up.py itself stopped on a clause or counting conflict, and
  the counting conflict is recomputed here from its literal lists;
* tight trace: the certificate's present and absent rows are among the
  literals of UP.json, and conditions (i) and (ii) of the F13 lemma are
  re-verified by a bottom-up enumeration (generators in increasing size,
  closing under unions) that shares no code with check_tight_trace_types.c.

Usage: python3 -B check_tight_trace_verify.py UP.json LOCAL.json
"""
import json
import sys

W = 9
sys.setrecursionlimit(10000)


def check_count(rec):
    present, absent = set(rec["present"]), set(rec["absent"])
    if present & absent:
        return True
    for i in range(W):
        with_i = sum(1 for s in present if s >> i & 1)
        without = sum(1 for s in range(1 << W) if not s >> i & 1 and s not in absent)
        if with_i > without:
            return True
    return False


def check_trace(rec, cert):
    pts, w = cert["points"], cert["weights"]
    m = len(pts)
    if m > 5 or len(w) != m or min(w) < 0:
        return False
    glob = lambda s: sum(1 << pts[j] for j in range(m) if s >> j & 1)
    present, absent = set(rec["present"]), set(rec["absent"])
    B = [s for s in range(1 << m) if glob(s) in present]
    A = [s for s in range(1 << m) if glob(s) in absent]
    if not B:
        return False
    total = sum(w)
    score = [2 * sum(w[j] for j in range(m) if s >> j & 1) - total for s in range(1 << m)]
    # Union closure of B, with the empty union.
    span = {0}
    for b in B:
        span |= {x | b for x in span}
    span = sorted(span)
    order = sorted(range(1 << m), key=lambda s: (bin(s).count("1"), s))
    bmask = sum(1 << b for b in B)
    amask = sum(1 << a for a in A)
    stats = {"families": 0, "min": None, "min_consistent": None}

    def members(K):
        out = []
        while K:
            low = K & -K
            out.append(low.bit_length() - 1)
            K ^= low
        return out

    def rec_(pos, K):
        if pos == len(order):
            if K:
                v = sum(score[s] for s in members(K))
                stats["families"] += 1
                if stats["min"] is None or v < stats["min"]:
                    stats["min"] = v
                if K & bmask == bmask and K & amask == 0:
                    if stats["min_consistent"] is None or v < stats["min_consistent"]:
                        stats["min_consistent"] = v
            return
        s = order[pos]
        rec_(pos + 1, K)
        if K >> s & 1:
            return
        # Add s as a generator: s with every union of B-sets and old members.
        new = K
        old = members(K)
        for beta in span:
            x = s | beta
            new |= 1 << x
            for t in old:
                new |= 1 << (x | t)
        rec_(pos + 1, new)

    # A set skipped at its turn can never return: later generators are at
    # least as large, and closure only adds proper supersets of a generator.
    # So each family is visited once: generated exactly by the sets added.
    rec_(0, 0)
    ok = stats["min"] >= 0 and (stats["min_consistent"] is None or stats["min_consistent"] > 0)
    print("   ", stats, "B", B, "weights", w)
    return ok


def main():
    up = json.load(open(sys.argv[1]))
    claims = json.load(open(sys.argv[2]))
    settled = []
    for name, claim in sorted(claims.items()):
        if claim.get("conflict"):
            ok = bool(up[name]["conflict"]) and check_count(up[name])
            kind = "counting"
        elif "certificate" in claim:
            ok = check_trace(up[name], claim["certificate"])
            kind = "tight trace"
        else:
            continue
        print(name, kind, "PASS" if ok else "FAIL")
        if ok:
            settled.append(name)
    print(len(settled), "cubes settled:", " ".join(settled))


if __name__ == "__main__":
    main()
