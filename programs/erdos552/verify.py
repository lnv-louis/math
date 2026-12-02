import itertools
import math
import subprocess
import sys
from collections import Counter
from functools import reduce
from operator import xor


def edges_of(graph6):
    n = graph6[0] - 63
    pairs = [(u, v) for v in range(n) for u in range(v)]
    bits = "".join(f"{c - 63:06b}" for c in graph6[1:])
    return n, {e for e, b in zip(pairs, bits) if b == "1"}


def cycles(n):
    for a, b, c, d in itertools.combinations(range(n), 4):
        yield {(a, b), (b, c), (c, d), (a, d)}
        yield {(a, b), (b, d), (c, d), (a, c)}
        yield {(a, c), (b, c), (b, d), (a, d)}


def check_graph(n, edges):
    missing = set(itertools.combinations(range(n), 2)) - edges
    covered = set()
    for cycle in cycles(n):
        difference = cycle - edges
        assert difference, "graph has a C4"
        if len(difference) == 1:
            covered.update(difference)
    degrees = Counter(v for e in edges for v in e)
    return covered == missing, min(degrees[v] for v in range(n))


def polarity(q):
    pts = [(1, a, b) for a in range(q) for b in range(q)]
    pts += [(0, 1, b) for b in range(q)] + [(0, 0, 1)]
    return len(pts), {
        (i, j)
        for i, j in itertools.combinations(range(len(pts)), 2)
        if orthogonal(q, pts[i], pts[j])
    }


def orthogonal(q, x, y):
    if q != 4:
        return sum(a * b for a, b in zip(x, y)) % q == 0
    return reduce(xor, (gf4_mul(a, b) for a, b in zip(x, y)), 0) == 0


def gf4_mul(a, b):
    product = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return product ^ 0b111 if product & 4 else product


def counts(field):
    return dict(tuple(map(int, pair.split(b":"))) for pair in field.split(b","))


def verify(path):
    rows = {}
    with open(path, "rb") as census:
        next(census)
        for line in census:
            fields = line.rstrip(b"\n").split(b"\t")
            n, candidates, saturated, best, deficit = map(int, fields[:5])
            witness_n, edges = edges_of(fields[5])
            assert n == witness_n and check_graph(n, edges) == (True, best)
            assert deficit == math.isqrt(n) - best
            assert sum(counts(fields[6]).values()) == saturated
            assert sum(counts(fields[7]).values()) == counts(fields[6])[best]
            rows[n] = (candidates, saturated, best, counts(fields[6]), counts(fields[7]))
    for n in range(1, 9):
        graphs = subprocess.check_output(["geng", "-qc", str(n)]).splitlines()
        histogram, shapes = Counter(), Counter()
        candidates = 0
        for graph in graphs:
            _, edges = edges_of(graph)
            if any(cycle <= edges for cycle in cycles(n)):
                continue
            candidates += 1
            saturated, delta = check_graph(n, edges)
            if saturated:
                histogram[delta] += 1
                shapes[delta, len(edges)] += 1
        best = max(histogram)
        assert rows[n] == (candidates, sum(histogram.values()), best, histogram,
                           {e: c for (d, e), c in shapes.items() if d == best})
    print("Independent unrestricted-geng/C4-insertion census agrees through N=8.")
    print(f"Census checked {len(rows)} saturated graph6 witnesses.")
    for q in (2, 3):
        n, edges = polarity(q)
        assert check_graph(n, edges) == (True, q)
        best = rows[n][2]
        assert best == q and rows[n][4][len(edges)] > 0
        print(f"ER_{q}: saturated, N={n}, edges={len(edges)}, extremal delta={q}.")


def verify_near_extremal(path):
    with open(path, "rb") as certificates:
        next(certificates)
        for line in certificates:
            n, delta, m, graph6 = line.rstrip(b"\n").split(b"\t")
            n, delta, m = int(n), int(delta), int(m)
            order, edges = edges_of(graph6)
            assert n == order and m == len(edges)
            assert check_graph(n, edges) == (True, delta)
            next_degree = delta + 1
            assert n <= next_degree * (next_degree - 1) + 1 and next_degree >= 3
            print(f"N={n}: saturated witness with delta={delta}, edges={m}; Moore endpoint upper bound applies.")
    n, edges = polarity(4)
    assert n == 21 and len(edges) == 50 and check_graph(n, edges) == (True, 4)
    print("ER_4: saturated, N=21, edges=50, extremal delta=4.")


def verify_filtered(path):
    with open(path, "rb") as census:
        next(census)
        for line in census:
            fields = line.rstrip(b"\n").split(b"\t")
            n, threshold, candidates, saturated, best, deficit = map(int, fields[:6])
            order, edges = edges_of(fields[6])
            assert n == order and check_graph(n, edges) == (True, best)
            assert deficit == math.isqrt(n) - best
            histogram, shapes = counts(fields[7]), counts(fields[8])
            assert threshold <= min(histogram) and best == max(histogram)
            assert sum(histogram.values()) == saturated <= candidates
            assert sum(shapes.values()) == histogram[best] and len(edges) in shapes
            print(f"Filtered N={n}: checked extremal witness and histogram totals.")


if __name__ == "__main__":
    verify(sys.argv[1])
    if len(sys.argv) > 2:
        verify_near_extremal(sys.argv[2])
    if len(sys.argv) > 3:
        verify_filtered(sys.argv[3])
