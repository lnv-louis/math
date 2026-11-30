"""Check the F6 trace-dominance inequality on small union-closed families."""

import random
from collections import Counter
from math import log, sqrt

from search_matching import union_closed_families, union_closure

PHI = (1 + sqrt(5)) / 2


def h(p: float) -> float:
    return 0.0 if p in (0.0, 1.0) else -p * log(p) - (1 - p) * log(1 - p)


def fiber_logs(family, s, weights):
    counts = Counter(a & s for a in family)
    total = sum(weights.values())
    return sum(w * log(counts[a & s]) for a, w in weights.items()) / total


def check(family, n, stats):
    rows = len(family)
    union_law = Counter(a | b for a in family for b in family)
    uniform = Counter(family)
    freq = [sum(1 for a in family if a >> i & 1) / rows for i in range(n)]
    p = max(freq)
    scale = PHI * (1 - p)
    for s in range(1, 1 << n):
        coords = [i for i in range(n) if s >> i & 1]
        lx = fiber_logs(family, s, uniform)
        lz = fiber_logs(family, s, union_law)
        hp = sum(h(freq[i]) for i in coords)
        hq = sum(h(2 * freq[i] - freq[i] ** 2) for i in coords)
        assert scale * hp <= hq + 1e-12
        stats["traces"] += 1
        if lz < lx - 1e-12:
            stats["below_input"] += 1
        if lx > 0:
            stats["min_ratio"] = min(stats["min_ratio"], lz / lx)
        if lz < scale * lx - 1e-12:
            stats["open"] += 1
        if max(Counter(a & s for a in family).values()) == min(
            Counter(a & s for a in family).values()
        ):
            stats["constant"] += 1
            assert lz >= scale * lx - 1e-12


def run(label, families, n):
    stats = Counter(traces=0, open=0, constant=0)
    stats["min_ratio"] = float("inf")
    count = 0
    for family in families:
        if len(family) >= 2:
            count += 1
            check(family, n, stats)
    print(
        f"{label}: families={count} traces={stats['traces']} "
        f"constant_fiber={stats['constant']} below_input={stats['below_input']} open={stats['open']} "
        f"min_LZ/LX={stats['min_ratio']:.4f}"
    )


def random_families(n, samples, seed):
    rng = random.Random(seed)
    for _ in range(samples):
        gens = [rng.randrange(1, 1 << n) for _ in range(rng.randrange(2, 7))]
        yield tuple(sorted(set(union_closure(gens)) | ({0} if rng.random() < 0.5 else set())))


def main():
    run("width 4 exhaustive", union_closed_families(4), 4)
    run("width 6 random", random_families(6, 3000, 6), 6)
    run("width 8 random", random_families(8, 300, 8), 8)


if __name__ == "__main__":
    main()
