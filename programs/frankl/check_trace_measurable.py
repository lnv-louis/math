"""Census of F7 trace certificates and the lighter-fiber condition."""

from collections import Counter
from math import inf, log

from check_trace_dominance import PHI, h, random_families
from search_matching import union_closed_families


def entropy(counts, total):
    return -sum((c / total) * log(c / total) for c in counts.values())


def minimize_tilt(patterns, masses, targets):
    """Numerically minimize log partition minus mean by exact coordinate updates."""
    total = sum(masses)
    weights = [c / total for c in masses]
    splits = [
        (q, [j for j, b in enumerate(patterns) if b & bit],
         [j for j, b in enumerate(patterns) if not b & bit])
        for bit, q in targets
        if 0 < q < 1
    ]
    value = log(total)
    for _ in range(1000):
        for q, ones, zeros in splits:
            a = sum(weights[j] for j in ones)
            b = sum(weights[j] for j in zeros)
            up, down = q / a, (1 - q) / b
            value -= q * log(up) + (1 - q) * log(down)
            for j in ones:
                weights[j] *= up
            for j in zeros:
                weights[j] *= down
        if all(abs(sum(weights[j] for j in ones) - q) <= 1e-9 for q, ones, _ in splits):
            return value
    raise RuntimeError(f"tilt did not converge: {patterns=}, {masses=}, {targets=}")


def structured_families():
    for u in range(1, 10):
        for s in range(1, 11 - u):
            top = (1 << u) - 1
            yield tuple(range(top + 1)) + tuple(top | (t << u) for t in range(1, 1 << s)), u + s


def run(label, families, certificates=False):
    family_count = traces = open_count = 0
    minimum = minimum_nontrivial = (inf, (), 0)
    slacks = [inf] * 4
    for family, n in families:
        if not family:
            continue
        family_count += 1
        rows = len(family)
        pairs = rows ** 2
        union = Counter(a | b for a in family for b in family)
        bits = [1 << i for i in range(n)]
        freq = {bit: sum(bool(a & bit) for a in family) / rows for bit in bits}
        scale = PHI * (1 - max(freq.values()))
        q = {bit: 2 * p - p ** 2 for bit, p in freq.items()}
        for s in range(1 << n):
            traces += 1
            counts = Counter(a & s for a in family)
            projected_union = Counter()
            for a, w in union.items():
                projected_union[a & s] += w
            logs = {b: log(c) for b, c in counts.items()}
            lx = sum(c * logs[b] for b, c in counts.items()) / rows
            lz = sum(w * logs[b] for b, w in projected_union.items()) / pairs
            margin = lz - scale * lx
            witness = (margin, family, s)
            minimum = min(minimum, witness)
            if lx > 0 and scale > 0:
                minimum_nontrivial = min(minimum_nontrivial, witness)
            open_count += margin < -1e-12
            if not certificates:
                continue

            targets = [(bit, q[bit]) for bit in bits if s & bit]
            patterns = list(counts)
            hx = entropy(counts, rows)
            hz = entropy(projected_union, pairs)
            floor = hz + lz
            local_scale = PHI * (1 - max((freq[bit] for bit, _ in targets), default=0))
            full = lz + sum(h(qi) for _, qi in targets)
            realized = lz + minimize_tilt(patterns, [1] * len(patterns), targets)
            moment = minimize_tilt(patterns, list(counts.values()), targets)
            gaps = (full - floor, realized - floor, moment - floor, hz - local_scale * hx)
            assert abs(hx + lx - log(rows)) <= 1e-9, (family, s, hx, lx)
            assert all(g >= -1e-7 for g in gaps[:3]), (family, s, gaps)
            assert gaps[3] >= -1e-9, (family, s, gaps[3])
            slacks = list(map(min, slacks, gaps))
    print(f"{label}: families={family_count} traces={traces} open={open_count}")
    for name, (margin, family, s) in (("all", minimum), ("L_X>0, p<1", minimum_nontrivial)):
        shown = family if len(family) <= 16 else (*family[:8], "...", *family[-4:])
        print(f"  min margin ({name})={margin:.12g}, N={len(family)}, F={shown}, trace={s:#x}")
    if certificates:
        print("  min slacks (full, realized, moment, trace CL): "
              + ", ".join(f"{g:.3g}" for g in slacks))


def main():
    run("width 4 exhaustive", ((f, 4) for f in union_closed_families(4)), certificates=True)
    for n, samples in ((6, 2000), (8, 200)):
        run(f"width {n} random", ((f, n) for f in random_families(n, samples, n)))
    run("structured, width <= 10", structured_families())


if __name__ == "__main__":
    main()
