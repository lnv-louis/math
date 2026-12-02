import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path

from pynauty import Graph, autgrp

from extend_min_degree import induced_edges
from polarity_parents import classical
from square_degree import check


VOLTAGES = (
    "5:2 7:2 8:1 9:1",
    "2:1 5:01 7:2 10:2 11:1",
    "3:01 4:1 5:0 10:0",
    "4:2 6:0 9:0 11:1",
    "6:1 7:1 8:2 10:2",
    "7:0 10:2",
    "7:12 9:2 11:2",
    "",
    "9:0 10:12 11:2",
    "11:01",
)


def lift():
    edges = list(combinations(range(3), 2))
    for i, row in enumerate(VOLTAGES):
        for item in row.split():
            j, labels = item.split(":")
            for label, x in product(labels, range(3)):
                edges.append((3*i+x, 3*int(j)+(x+int(label)) % 3))
    return edges


def group_data(near):
    gens, size, exponent, orbits, _ = autgrp(Graph(len(near), adjacency_dict=dict(enumerate(near))))
    order = int(size*10**exponent)
    identity = tuple(range(len(near)))
    queue = [identity]
    seen = {identity}
    for a in queue:
        assert all({a[v] for v in row} == near[a[u]] for u, row in enumerate(near))
        for b in gens:
            c = tuple(a[v] for v in b)
            if c not in seen:
                seen.add(c)
                queue.append(c)
    assert len(seen) == order
    return order, Counter(Counter(orbits).values()), seen


def check36():
    path = Path(__file__).with_name("min-degree-hog-witnesses.json")
    published = list(map(tuple, json.loads(path.read_text())["36"]))
    for name, edges, expected in (("Boza", published, (32, 8, 3, {1: 3, 3: 11})),
                                   ("Lift", lift(), (25, 7, 6, {3: 2, 6: 5}))):
        near = check(36, 6, edges)
        leave = [{v for v, other in enumerate(near) if u != v and not row & other}
                 for u, row in enumerate(near)]
        assert {len(row) for row in leave} == {5}

        def triangles(rows):
            return sum(v in rows[u] and w in rows[u] and w in rows[v]
                       for u, v, w in combinations(range(36), 3))

        t, l = triangles(near), triangles(leave)
        g, orbits, elements = group_data(near)
        assert (t, l, g, orbits) == expected
        assert group_data(leave)[0] == g
        involutions = [a for a in elements if any(a[v] != v for v in range(36))
                       and all(a[a[v]] == v for v in range(36))]
        assert all(sum(a[v] == v for v in range(36)) == 2 for a in involutions)
        assert len(involutions) == (0 if name == "Boza" else 3)
        if name == "Boza":
            assert {1, 2} <= leave[0] and 1 not in leave[2]
            cycle = [0, 1, 34, 17, 13, 27, 11, 15, 18, 28, 35, 2]
            assert {e for e in edges if e[1] in leave[e[0]]} == {
                tuple(sorted(pair)) for pair in zip(cycle, cycle[1:]+cycle[:1])}
        else:
            assert all(((u//3)*3+(u+1) % 3, (v//3)*3+(v+1) % 3) in edges
                       or ((v//3)*3+(v+1) % 3, (u//3)*3+(u+1) % 3) in edges
                       for u, v in edges)
        print(f"{name}: {t} graph triangles, {l} leave triangles, automorphism order {g}, "
              f"orbit sizes {dict(sorted(orbits.items()))}.")


def check_grids():
    p = classical(16)
    for m, d in ((14, 12), (15, 14)):
        keep = [16*y+z for y, z in product(range(m), repeat=2)]
        check(m*m, d, induced_edges(p, keep))
    q = 19
    p = classical(q)
    points = [(1, y, z) for y, z in product(range(q), repeat=2)]
    points += [(0, 1, z) for z in range(q)]+[(0, 0, 1)]
    lines = [{i for i, (_, y, z) in enumerate(points) if y == s*z % q}
             for s in range(3)]
    poles = {p.index(line) for line in lines}
    deleted = set.union(poles, *lines)-{1, 2, 3, 4}
    keep = sorted(set(range(len(p)))-deleted)
    assert len(keep) == 324
    check(324, 16, induced_edges(p, keep))


if __name__ == "__main__":
    check36()
    check_grids()
