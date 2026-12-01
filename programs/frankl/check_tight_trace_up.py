"""F13: unit propagation on base(9) from check_half_frequency_cubes.py.

The cardinality encoder is replaced by pysat_stub, so the clause set is a
subset (up to auxiliary renaming) of the F12 CNF.  Half-frequency is
applied as a direct counting rule on row variables: for a point i, rows
known present that contain i cannot outnumber rows not known absent that
avoid i; at equality the remaining rows are forced.  All points are tested
for a conflict before any row is forced.

Usage: python3 -B check_tight_trace_up.py OUT.json
"""
import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "pysat_stub"))
sys.path.insert(1, HERE)
sys.dont_write_bytecode = True
from check_half_frequency_cubes import base, cubes, rows_of_size  # noqa: E402

W = 9
R = 1 << W


def nine_cubes():
    """The F12 split, checked against the repo's own search_cubes."""
    parts = list(cubes(W))
    out = parts[:-1]
    quads = rows_of_size(W, 4)
    for j, q in enumerate(quads):
        out.append(parts[-1] + [-r - 1 for r in quads[:j]] + [q + 1])
    out.append(parts[-1] + [-r - 1 for r in quads])
    from check_half_frequency_nine import search_cubes

    assert out == list(search_cubes(W))
    return out


def main():
    nvars, clauses = base(W)
    occ = {}
    for ci, c in enumerate(clauses):
        for lit in c:
            occ.setdefault(lit, []).append(ci)
    cs = nine_cubes()
    assert len(cs) == 247
    verified = {int(line[1:]) for line in open(os.path.join(HERE, "f12_verified_cubes.txt"))}
    result = {}
    for k, units in enumerate(cs):
        if k in verified:
            continue
        val = {}
        conflict = None
        queue = []

        def assign(lit, why):
            nonlocal conflict
            v = val.get(abs(lit))
            if v is None:
                val[abs(lit)] = lit > 0
                queue.append(lit)
            elif v != (lit > 0):
                conflict = why

        for c in clauses:
            if len(c) == 1:
                assign(c[0], "unit")
        for u in units:
            assign(u, "cube")
        while conflict is None:
            while queue and conflict is None:
                lit = queue.pop()
                for ci in occ.get(-lit, ()):
                    c = clauses[ci]
                    free = None
                    sat = False
                    nfree = 0
                    for l in c:
                        v = val.get(abs(l))
                        if v is None:
                            nfree += 1
                            free = l
                        elif v == (l > 0):
                            sat = True
                            break
                    if sat:
                        continue
                    if nfree == 0:
                        conflict = "clause"
                        break
                    if nfree == 1:
                        assign(free, "clause")
            if conflict is not None:
                break
            # Half-frequency counting rule on row variables.
            tight = []
            for i in range(W):
                present_with = sum(1 for s in range(R) if s >> i & 1 and val.get(s + 1) is True)
                open_without = sum(1 for s in range(R) if not s >> i & 1 and val.get(s + 1) is not False)
                if present_with > open_without:
                    known = sum(1 for s in range(R) if val.get(s + 1) is True)
                    conflict = f"{known} rows forced; count point {i}: {present_with} > {open_without}"
                    break
                if present_with == open_without:
                    tight.append(i)
            if conflict is not None:
                break
            for i in tight:
                for s in range(R):
                    if val.get(s + 1) is None:
                        assign(-(s + 1) if s >> i & 1 else s + 1, "count")
            if not queue:
                break
        result[f"c{k:03}"] = {
            "conflict": conflict,
            "present": sorted(s for s in range(R) if val.get(s + 1) is True),
            "absent": sorted(s for s in range(R) if val.get(s + 1) is False),
        }
    json.dump(result, open(sys.argv[1], "w"))
    dead = [k for k, r in result.items() if r["conflict"]]
    print(len(result), "unverified cubes;", len(dead), "refuted by propagation:", dead)
    for k in dead:
        print(k, result[k]["conflict"])


if __name__ == "__main__":
    main()
