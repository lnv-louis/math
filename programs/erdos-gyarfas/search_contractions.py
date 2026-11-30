#!/usr/bin/env python3
from collections import Counter


CAGES = {
    "Harries": [-29, -19, -13, 13, 21, -27, 27, 33, -13, 13, 19, -21, -33, 29] * 5,
    "Harries-Wong": [
        9, 25, 31, -17, 17, 33, 9, -29, -15, -9, 9, 25, -25, 29, 17, -9,
        9, -27, 35, -9, 9, -17, 21, 27, -29, -9, -25, 13, 19, -9, -33,
        -17, 19, -31, 27, 11, -25, 29, -33, 13, -13, 21, -29, -21, 25,
        9, -11, -19, 29, 9, -27, -19, -13, -35, -9, 9, 17, 25, -9, 9, 27,
        -27, -21, 15, -9, 29, -29, 33, -9, -25,
    ],
}


def contract_cycle_edge(shifts, start):
    n = len(shifts)
    graph = [set() for _ in range(n - 1)]

    def image(v):
        return ((v - start) % n) % (n - 1)

    for v, shift in enumerate(shifts):
        for w in ((v + 1) % n, (v + shift) % n):
            a, b = image(v), image(w)
            if a != b:
                graph[a].add(b)
                graph[b].add(a)
    return graph


def find_cycle(graph, length):
    def extend(path):
        if len(path) == length:
            return path if path[0] in graph[path[-1]] else None
        for v in sorted(graph[path[-1]]):
            if v > path[0] and v not in path:
                cycle = extend(path + (v,))
                if cycle is not None:
                    return cycle
        return None

    for v in range(len(graph)):
        cycle = extend((v,))
        if cycle is not None:
            return cycle
    return None


def main():
    for name, shifts in CAGES.items():
        for start in range(len(shifts)):
            graph = contract_cycle_edge(shifts, start)
            n = len(graph)
            assert Counter(map(len, graph)) == {3: n - 1, 4: 1}
            assert len(graph[0]) == 4
            assert all(v + 1 in graph[v] for v in range(n - 1))
            assert all(find_cycle(graph, k) is None for k in (3, 4, 5, 6, 8))
            cycle = find_cycle(graph, 16)
            assert cycle is not None, (name, start)
            if start == 0:
                print(f"{name}, edge ({len(shifts) - 1}, 0): C16 {cycle}")
        print(f"{name}: {len(shifts)} contractions, all without C3/C4/C5/C6/C8, all with C16")


if __name__ == "__main__":
    main()
