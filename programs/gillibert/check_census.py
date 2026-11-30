#!/usr/bin/env python3
"""Check Gillibert census certificates with the Python standard library."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import tarfile


CUBIC_SHA256 = "4bac89beec1465265318266117c38a2c1680e73a21efd322411207cef5313088"
SKIENA_SHA256 = "779d37523556024780c070c7c4140543ec21478bb92c9d1ee36eacb7f83a3328"
SKIENA_TOTALS = (2, 2, 4, 3, 8, 4, 14, 9, 22, 8, 74, 14, 56, 48, 286, 36, 380, 60)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def edge(u, v):
    return (u, v) if u < v else (v, u)


def neighbors(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in sorted(edges):
        adj[u].append(v)
        adj[v].append(u)
    return adj


def connected(n, edges):
    adj = neighbors(n, edges)
    seen = {0}
    stack = [0]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == n


def sparse6(line):
    require(line.startswith(":"), "expected sparse6")
    data = [ord(c) - 63 for c in line[1:]]
    require(data and all(0 <= v < 64 for v in data), "invalid sparse6 bytes")
    if data[0] == 63:
        require(len(data) >= 4 and data[1] != 63, "unsupported sparse6 order")
        n = (data[1] << 12) + (data[2] << 6) + data[3]
        data = data[4:]
    else:
        n, *data = data
    require(n >= 2, "invalid order")
    width = (n - 1).bit_length()
    bits = "".join(f"{v:06b}" for v in data)
    v = 0
    edges = set()
    for i in range(0, len(bits) - width, width + 1):
        v += int(bits[i])
        u = int(bits[i + 1:i + width + 1], 2)
        if u >= n or v >= n:
            break
        if u > v:
            v = u
        else:
            require(u != v and (u, v) not in edges, "not a simple sparse6 graph")
            edges.add((u, v))
    return n, edges


def checked_bytes(path, digest):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, f"unexpected dataset: {path}")
    return data


def census(data_dir, cubic_max, general_max):
    if cubic_max:
        path = data_dir / "cubicvt4-300g6.txt"
        for line, code in enumerate(checked_bytes(path, CUBIC_SHA256).decode().splitlines(), 1):
            n, edges = sparse6(code)
            if n <= cubic_max:
                require(all(len(row) == 3 for row in neighbors(n, edges)), "not cubic")
                require(connected(n, edges), "disconnected cubic census record")
                yield f"cubic:{line}", n, edges
    if general_max:
        path = data_dir / "skiena.tar.gz"
        checked_bytes(path, SKIENA_SHA256)
        with tarfile.open(path) as archive:
            for n in range(2, general_max + 1):
                with archive.extractfile(f"graphs/trans{n:02d}.m") as member:
                    raw = member.read().decode()
                count = SKIENA_TOTALS[n - 2]
                match = re.fullmatch(r"Graph\[(\{.*\}),\s*CircularEmbedding\[(\d+)\]\]\s*",
                                     raw, flags=re.DOTALL)
                require(match and int(match[2]) == n * count, f"unexpected trans{n:02d} layout")
                blocks = [set() for _ in range(count)]
                for a, b in re.findall(r"\{(\d+)\s*,\s*(\d+)\}", match[1]):
                    i, u = divmod(int(a) - 1, n)
                    j, v = divmod(int(b) - 1, n)
                    require(0 <= i == j < count and u != v, f"bad trans{n:02d} edge")
                    e = edge(u, v)
                    require(e not in blocks[i], f"duplicate trans{n:02d} edge")
                    blocks[i].add(e)
                for i, edges in enumerate(blocks, 1):
                    if connected(n, edges):
                        yield f"general:{n}:{i}", n, edges


def orbits(items, moves):
    unseen = set(items)
    groups = []
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        group = [start]
        for x in group:
            for move in moves:
                y = move(x)
                if y in unseen:
                    unseen.remove(y)
                    group.append(y)
        groups.append(group)
    return groups


def edge_orbits(n, edges, generators):
    vertices = set(range(n))
    for g in generators:
        require(len(g) == n and set(g) == vertices, "generator is not a permutation")
        require({edge(g[u], g[v]) for u, v in edges} == edges,
                "generator does not preserve edges")
    require(len(orbits(vertices, [g.__getitem__ for g in generators])) == 1,
            "generators do not act transitively on vertices")
    return orbits(edges, [lambda e, g=g: edge(g[e[0]], g[e[1]]) for g in generators])


def counts_for_path(n, orbit_of, group_count, path):
    require(len(path) == n and set(path) == set(range(n)), "not a vertex ordering")
    counts = [0] * group_count
    for u, v in zip(path, path[1:]):
        e = edge(u, v)
        require(e in orbit_of, "path uses a nonedge")
        counts[orbit_of[e]] += 1
    return counts


def verify(n, edges, record):
    groups = edge_orbits(n, edges, record["generators"])
    orbit_of = {e: i for i, group in enumerate(groups) for e in group}
    total = [0] * len(groups)
    family = record["paths"]
    require(family, "empty path certificate")
    for weight, path in family:
        require(type(weight) is int and weight > 0, "path multiplicity must be positive integer")
        for i, count in enumerate(counts_for_path(n, orbit_of, len(groups), path)):
            total[i] += weight * count
    require(total[0] > 0 and all(c * len(groups[0]) == total[0] * len(g)
                                for c, g in zip(total, groups)), "non-uniform orbit rates")
    return len(groups), len(family)


def arguments(parser):
    parser.add_argument("data_dir", type=Path)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("--cubic-max", type=int, default=0, choices=[0, *range(4, 301)],
                        metavar="N")
    parser.add_argument("--general-max", type=int, default=0, choices=[0, *range(2, 20)],
                        metavar="N")
    args = parser.parse_args()
    if not (args.cubic_max or args.general_max):
        parser.error("choose at least one census range")
    return args


def main():
    args = arguments(argparse.ArgumentParser(description=__doc__))
    records = {}
    for line in args.certificates.read_text().splitlines():
        record = json.loads(line)
        key = record["id"]
        require(key not in records, f"duplicate certificate: {key}")
        records[key] = record
    tally = Counter()
    for key, n, edges in census(args.data_dir, args.cubic_max, args.general_max):
        require(key in records, f"missing certificate: {key}")
        try:
            orbit_count, path_count = verify(n, edges, records.pop(key))
        except ValueError as error:
            raise ValueError(f"{key}: {error}") from error
        label = key.split(":")[0]
        tally[label, "graphs"] += 1
        tally[label, "one-orbit"] += orbit_count == 1
        tally[label, "mixed"] += path_count > 1
    require(not records, f"out-of-range certificates: {sorted(records)[:5]}")
    for label in ("cubic", "general"):
        if tally[label, "graphs"]:
            print(f"{label}: {tally[label, 'graphs']} graphs verified; "
                  f"{tally[label, 'one-orbit']} with one edge orbit; "
                  f"{tally[label, 'mixed']} use multiple seed paths")


if __name__ == "__main__":
    main()
