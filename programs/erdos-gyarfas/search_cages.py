#!/usr/bin/env python3
from collections import deque

from search_contractions import CAGES as HARRIES_CAGES, find_cycle


# LCF shifts from Sage's sage/graphs/generators/smallgraphs.py.
CAGES = {
    "Balaban 10-cage": (70, 10, [
        -9, -25, -19, 29, 13, 35, -13, -29, 19, 25, 9, -29, 29, 17, 33,
        21, 9, -13, -31, -9, 25, 17, 9, -31, 27, -9, 17, -19, -29, 27,
        -17, -9, -29, 33, -25, 25, -21, 17, -17, 29, 35, -29, 17, -17,
        21, -25, 25, -33, 29, 9, 17, -27, 29, 19, -17, 9, -27, 31, -9,
        -17, -25, 9, 31, 13, -9, -21, -33, -17, -29, 29,
    ]),
    **{name: (70, 10, shifts) for name, shifts in HARRIES_CAGES.items()},
    "Balaban 11-cage": (112, 11, [
        44, 26, -47, -15, 35, -39, 11, -27, 38, -37, 43, 14, 28, 51,
        -29, -16, 41, -11, -26, 15, 22, -51, -35, 36, 52, -14, -33,
        -26, -46, 52, 26, 16, 43, 33, -15, 17, -53, 23, -42, -35, -28,
        30, -22, 45, -44, 16, -38, -16, 50, -55, 20, 28, -17, -43,
        47, 34, -26, -41, 11, -36, -23, -16, 41, 17, -51, 26, -33,
        47, 17, -11, -20, -30, 21, 29, 36, -43, -52, 10, 39, -28, -17,
        -52, 51, 26, 37, -17, 10, -10, -45, -34, 17, -26, 27, -21,
        46, 53, -10, 29, -50, 35, 15, -47, -29, -41, 26, 33, 55, -17,
        42, -26, -36, 16,
    ]),
    "Tutte 12-cage": (126, 12, [
        17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11,
        -21, -57, 59, -17,
    ] * 7),
}


def add_edge(graph, v, w):
    graph[v].add(w)
    graph[w].add(v)


def lcf_graph(shifts):
    n = len(shifts)
    graph = [set() for _ in shifts]
    for v, shift in enumerate(shifts):
        add_edge(graph, v, (v + 1) % n)
        add_edge(graph, v, (v + shift) % n)
    return graph


def edges(graph):
    for v, neighbors in enumerate(graph):
        for w in sorted(neighbors):
            if v < w:
                yield v, w


def girth(graph):
    shortest = None
    # A shortest path between the endpoints of a deleted edge closes a cycle.
    for a, b in edges(graph):
        queue = deque([(a, 0)])
        seen = {a}
        while queue:
            v, distance = queue.popleft()
            if v == b:
                length = distance + 1
                shortest = length if shortest is None else min(shortest, length)
                break
            for w in graph[v] - seen:
                if (v, w) != (a, b):
                    seen.add(w)
                    queue.append((w, distance + 1))
    return shortest


def contract_edge(graph, edge):
    a, b = edge
    image = {v: i for i, v in enumerate(v for v in range(len(graph)) if v != b)}
    image[b] = image[a]
    contracted = [set() for _ in range(len(graph) - 1)]
    for v, w in edges(graph):
        if image[v] != image[w]:
            add_edge(contracted, image[v], image[w])
    return contracted


def is_connected(graph, vertices):
    if not vertices:
        return False
    start = next(iter(vertices))
    seen = {start}
    stack = [start]
    while stack:
        for w in (graph[stack.pop()] & vertices) - seen:
            seen.add(w)
            stack.append(w)
    return seen == vertices


def has_h3_hypotheses(graph):
    n = len(graph)
    degrees = list(map(len, graph))
    vertices = set(range(n))
    cubic = {v for v in vertices if degrees[v] == 3}
    high = {v for v in vertices if degrees[v] >= 4}
    if n < 29 or min(degrees) < 3 or len(high) != 1:
        return False
    if not is_connected(graph, vertices):
        return False
    if any(find_cycle(graph, k) is not None for k in (3, 4, 5, 6, 8)):
        return False
    for v, neighbors in enumerate(graph):
        within_two = {v} | neighbors
        within_two.update(w for u in neighbors for w in graph[u])
        if len(within_two) == n or not (neighbors & cubic):
            return False
        if 2 + sum(degrees[u] for u in neighbors) > n or 3 * degrees[v] + 2 > n:
            return False
    # Any nonempty cubic-closed set meets the connected cubic subgraph and
    # contains it; if proper, it omits only the high vertex, with all its
    # neighbors in the set.
    return (
        len(cubic) >= 4
        and is_connected(graph, cubic)
        and 8 * n <= 11 * len(cubic)
        and 11 * len(high) <= 3 * n
    )


def main():
    for name, (order, expected_girth, shifts) in CAGES.items():
        graph = lcf_graph(shifts)
        if len(graph) != order or any(v in ws or len(ws) != 3 for v, ws in enumerate(graph)):
            raise ValueError(f"{name}: expected a simple cubic graph of order {order}")
        actual_girth = girth(graph)
        if actual_girth != expected_girth:
            raise ValueError(f"{name}: expected girth {expected_girth}, got {actual_girth}")

        failed_hypotheses = []
        c32_search = {}
        cage_edges = list(edges(graph))
        for edge in cage_edges:
            contracted = contract_edge(graph, edge)
            if not has_h3_hypotheses(contracted):
                failed_hypotheses.append(edge)
            if find_cycle(contracted, 16) is None:
                c32_search[edge] = find_cycle(contracted, 32)

        summary = (
            f"{name}: {len(cage_edges)} edges contracted, "
            f"all hypotheses hold? {not failed_hypotheses}, "
            f"all have C16? {not c32_search}"
        )
        if failed_hypotheses:
            summary += f", failed checks at {failed_hypotheses}"
        if c32_search:
            summary += f", C32 search for edges without C16: {c32_search}"
        print(summary)


if __name__ == "__main__":
    main()
