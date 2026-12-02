import argparse
from collections import Counter
from itertools import combinations, product
from math import isqrt
from pathlib import Path

from pynauty import Graph, autgrp


def semiplane(q, kind):
    if kind == "C":
        rows = [{m*q+(x*m-y) % q for m in range(q)}
                for x, y in product(range(q), repeat=2)]
        parts = [x for x, _ in product(range(q), repeat=2)]
        return rows, parts
    assert kind == "L"
    points = list(product(range(q), repeat=2))[1:]
    index = {v: i for i, v in enumerate(points)}
    rows, parts = [], []
    for x, y in points:
        pairs = ([(a, (1-x*a)*pow(y, -1, q) % q) for a in range(q)] if y
                 else [(pow(x, -1, q), b) for b in range(q)])
        rows.append({index[p] for p in pairs})
        parts.append(y*pow(x, -1, q) % q if x else q)
    return rows, parts


def verify_rows(rows, k, b):
    v = len(rows)
    assert v == k*(k-1)+b and v % b == 0
    parallel = [{j for j in range(v) if i == j or not row & rows[j]}
                for i, row in enumerate(rows)]
    for i, row in enumerate(rows):
        assert len(row) == k and row <= set(range(v)) and len(parallel[i]) == b
        assert all(parallel[j] == parallel[i] for j in parallel[i])
        for j in range(i):
            assert len(row & rows[j]) == int(j not in parallel[i])
    return parallel


def verify_symmetric(rows):
    assert all(i in rows[j] for i, row in enumerate(rows) for j in row)


def compose(a, b):
    return tuple(a[i] for i in b)


def baker(path):
    header, body = path.read_text().strip().split("\n", 1)
    rows = [set(map(int, row.split(","))) for row in body.rstrip(".;").split(";")]
    assert header == "n90" and len(rows) == 90
    assert all(len(row) == 7 and row <= set(range(90)) for row in rows)
    verify_symmetric(rows)
    points = {0}
    while True:
        lines = {b for a in points for b in rows[a]}
        more = {b for a in lines for b in rows[a]}
        if more == points:
            break
        points = more
    assert len(points) == len(lines) == 45 and not points & lines
    for side, other in ((points, lines), (lines, points)):
        index = {v: i for i, v in enumerate(sorted(other))}
        verify_rows([{index[j] for j in rows[i]} for i in sorted(side)], 7, 3)

    generators, size, exponent, _, _ = autgrp(Graph(90, adjacency_dict=dict(enumerate(rows))))
    identity = tuple(range(90))
    group, seen = [identity], {identity}
    for g in group:
        for s in generators:
            p = compose(s, g)
            if p not in seen:
                seen.add(p)
                group.append(p)
    assert len(seen) == size*10**exponent == 15120
    polarities = {p for p in group if p[0] in lines and compose(p, p) == identity}
    counts, classes = Counter(), []
    index = {v: i for i, v in enumerate(sorted(points))}
    inverse = [tuple(s.index(i) for i in range(90)) for s in generators]
    while polarities:
        root = min(polarities)
        orbit = [root]
        polarities.remove(root)
        for p in orbit:
            for s, si in zip(generators, inverse):
                z = compose(s, compose(p, si))
                if z in polarities:
                    polarities.remove(z)
                    orbit.append(z)
        quotient = [{index[root[j]] for j in rows[i]} for i in sorted(points)]
        verify_symmetric(quotient)
        verify_rows(quotient, 7, 3)
        loops = sum(i in row for i, row in enumerate(quotient))
        simple = [row-{i} for i, row in enumerate(quotient)]
        assert all(len(a & b) <= 1 for a, b in combinations(simple, 2))
        assert min(map(len, simple)) == 6 and sum(map(len, simple)) == 315-loops
        counts[loops] += len(orbit)
        classes.append((len(orbit), loops, (315-loops)//2))
    assert counts == {7: 315, 15: 63} and len(classes) == 2
    print(f"Baker: 15120 incidence automorphisms, 378 polarities in 2 classes {sorted(classes)}.")


def verify_moore():
    for k, n, edges in ((2, 5, [(i, (i+1) % 5) for i in range(5)]),
                        (3, 10, [(i, (i+1) % 5) for i in range(5)]
                         + [(5+i, 5+(i+2) % 5) for i in range(5)]
                         + [(i, 5+i) for i in range(5)])):
        neighbors = [set() for _ in range(n)]
        for a, b in edges:
            neighbors[a].add(b)
            neighbors[b].add(a)
        assert all(len(row) == k for row in neighbors)
        for i, j in combinations(range(n), 2):
            assert len(neighbors[i] & neighbors[j]) + (i in neighbors[j]) == 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("baker_graph", type=Path)
    args = parser.parse_args()
    for q in (5, 7, 11, 13, 17, 19):
        assert all(q % p for p in range(2, isqrt(q)+1))
        for kind, b in (("C", q), ("L", q-1)):
            rows, parts = semiplane(q, kind)
            verify_symmetric(rows)
            parallel = verify_rows(rows, q, b)
            assert all(all((j in parallel[i]) == (parts[i] == parts[j])
                           for j in range(len(rows))) for i in range(len(rows)))
    print("Checked the block adjacency-square identity on 12 type C/L polarity matrices.")
    verify_moore()
    print("Checked the excess-matrix identity on the Moore cycle and Petersen graph.")
    baker(args.baker_graph)


if __name__ == "__main__":
    main()
