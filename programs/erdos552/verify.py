import itertools
import math
import subprocess
import sys
from collections import Counter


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
        if sum(a * b for a, b in zip(pts[i], pts[j])) % q == 0
    }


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


if __name__ == "__main__":
    verify(sys.argv[1])
