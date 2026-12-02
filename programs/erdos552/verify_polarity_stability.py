from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from math import comb, isqrt
from pathlib import Path

from verify import edges_of
from verify_degree_six import witnesses
from verify_late_deficit import adjacency, multiply


def radial_213():
    r = 16
    points = [(x, y) for x, y in product(range(r), repeat=2) if x or y]
    radial = [p for p in points if p[0] == 0 or p[1] == 0 or p[0] == p[1]]
    removed = set(radial[:len(points) - 213])
    keep = [p for p in points if p not in removed]

    def determinant(p, v):
        return multiply(p[0], v[1], r, 0b10011) ^ multiply(p[1], v[0], r, 0b10011)

    graph = adjacency(213, {(u, v) for u, v in combinations(range(213), 2)
                            if determinant(keep[u], keep[v]) == 1})
    cliques = [{u for u, p in enumerate(keep) if determinant(p, (0, a)) == 1}
               for a in range(1, r)]
    assert set().union(*cliques) == set(range(213)) and sum(map(len, cliques)) == 213
    assert all(len(graph[u] & group) <= 1 for group in cliques for u in group)
    return graph, cliques


def inspect(graph):
    n = len(graph)
    vertices = set(range(n))
    degrees = list(map(len, graph))
    d = min(degrees)
    q = isqrt(n)
    defect = [set() for _ in graph]
    for u, v in combinations(range(n), 2):
        count = len(graph[u] & graph[v])
        assert count <= 1
        if not count:
            defect[u].add(v)
            defect[v].add(u)
    excess = [degree-d for degree in degrees]
    tau = n-1-d*(d-1)
    assert all(len(defect[u]) == tau-(d-1)*excess[u]-sum(excess[v] for v in row)
               for u, row in enumerate(graph))
    missing_pairs = sum(map(len, defect))//2
    assert missing_pairs == comb(n, 2)-sum(comb(k, 2) for k in degrees)

    expansions = 0
    addable = Counter()
    minimum = n
    for line, row in enumerate(graph):
        for point in vertices - row:
            blocked = len(row - defect[point])
            paths = sum(len(graph[other] & graph[point]) for other in row)
            assert blocked == paths
            if not blocked:
                addable[point == line] += 1
            if blocked == len(row):
                expansions += 1
            minimum = min(minimum, blocked)
    print(f"N={n}, q={q}: degrees {dict(sorted(Counter(degrees).items()))}; "
          f"degree >= q: {sum(k >= q for k in degrees)}/{n}.")
    print(f"  Defect pairs {missing_pairs}/{comb(n, 2)}; max defect degree {max(map(len, defect))}; "
          f"pair-clique extensions {expansions}.")
    print(f"  Legal missing incidences: {addable[False]} off-diagonal, {addable[True]} diagonal; "
          f"minimum blockers {minimum}.")
    return defect, addable, minimum


def inspect_trimmed(graph, max_size=None):
    q = isqrt(len(graph))
    order = q*q+q+1
    if max_size is None:
        max_size = q+1
    vertices = set(range(order))
    lines = [row & vertices for row in graph[:order]]

    def dual(rows):
        cols = [set() for _ in rows]
        for i, row in enumerate(rows):
            for j in row:
                cols[j].add(i)
        return cols

    for discarded in range(max(0, max(map(len, lines))-max_size)+1):
        cols = dual(lines)
        cap = max(map(len, lines+cols))
        if cap <= max_size:
            break
        copies = [set(row) for row in lines]
        missing_left = (i for i, row in enumerate(lines) for _ in range(cap-len(row)))
        missing_right = (i for i, row in enumerate(cols) for _ in range(cap-len(row)))
        for i, j in zip(missing_left, missing_right, strict=True):
            copies[i].add(j)
        matched = {}

        def augment(i, visited):
            for j in sorted(copies[i] - visited):
                if j in visited:
                    continue
                visited.add(j)
                if j not in matched or augment(matched[j], visited):
                    matched[j] = i
                    return True
            return False

        assert all(augment(i, set()) for i in sorted(vertices))
        for j, i in matched.items():
            lines[i].discard(j)
        assert max(map(len, lines+dual(lines))) < cap

    lower = min(map(len, graph)) - (len(graph)-order) - discarded
    for rows in (lines, dual(lines)):
        assert all(lower <= len(row) <= max_size for row in rows)
        assert all(len(a & b) <= 1 for a, b in combinations(rows, 2))
        assert all(sum(len(rows[j])-1 for j in row) >= lower*(lower-1)
                   for row in dual(rows))
    sizes = list(map(len, lines + dual(lines)))
    print(f"  Order-{q} partial incidence: {order} points and lines, sizes {min(sizes)}..{max(sizes)}.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    args = parser.parse_args()
    row = next(line for line in Path(__file__).with_name("late_windows.tsv").read_bytes().splitlines()
               if line.startswith(b"33\t"))
    n33, e33 = edges_of(row.split()[-1])
    n45, e45 = next((n, e) for n, e in witnesses() if n == 45)
    e185 = {tuple(sorted(map(int, line.split()))) for line in args.checkpoint.read_text().splitlines()}
    graph185 = adjacency(185, e185)
    assert sorted(len(row) for row in graph185 if len(row) < 12) == [10, 11]
    for graph in (adjacency(n33, e33), adjacency(n45, e45), graph185):
        inspect(graph)
        inspect_trimmed(graph)
    graph, cliques = radial_213()
    defect, addable, minimum = inspect(graph)
    inspect_trimmed(graph)
    assert minimum >= 16-7 and not addable
    assert all(group - {u} <= defect[u] for group in cliques for u in group)
    assert sum(len(row) >= 14 for row in graph) <= 3*17
    print("N=213: 15 defect cliques partition all points; pair-complete subsets have size <=15 "
          "(<=30 even after adding loops).")
    print("N=213: extra check of balanced incidence trimming to cap 14:")
    inspect_trimmed(graph, max_size=14)
