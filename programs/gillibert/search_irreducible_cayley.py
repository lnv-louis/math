#!/usr/bin/env python3
"""Certify Cayley graphs on non-Iwasawa groups via irreducible generating sets.

A generating set splits when it is the disjoint union of two generating sets.
The two Cayley subgraphs then partition the edges, so fair traversals of both
mix to one of the whole graph (SubgraphMixing.lean). It suffices to certify the
generating sets that do not split, one per automorphism orbit.
"""

import argparse
from collections import Counter
import json
from multiprocessing import Pool
from pathlib import Path
import subprocess
import time

import pynauty

from check_census import edge_orbits, neighbors, verify
import ctypes
from fractions import Fraction
from random import Random

from search_dihedral_exact import compositions, exact_mixture, exact_path_family, load_oracle

HERE = Path(__file__).resolve().parent
BUDGETS = (2_000, 20_000, 200_000, 2_000_000, 0)


def sampled_family(n, colors, oracle, tries=400):
    """Mix random Hamiltonian paths, ignoring colors while searching."""
    k = max(colors.values()) + 1
    sizes = [list(colors.values()).count(c) for c in range(k)]
    target = [Fraction((n - 1) * s, len(colors)) for s in sizes]
    matrix = (ctypes.c_int * (n * n))(
        *(0 if (min(u, v), max(u, v)) in colors else -1 for u in range(n) for v in range(n)))
    output = (ctypes.c_int * n)()
    rng = Random(repr(sorted(colors.items())))
    paths = {}
    for attempt in range(tries):
        if oracle(n, 1, matrix, (ctypes.c_int * 1)(n - 1), output, 20_000,
                  rng.getrandbits(32)) != 1:
            continue
        path = list(output)
        profile = [0] * k
        for u, v in zip(path, path[1:]):
            profile[colors[(min(u, v), max(u, v))]] += 1
        if tuple(profile) not in paths:
            paths[tuple(profile)] = path
            mix, _ = exact_mixture(target, paths)
            if mix is not None:
                return mix
    if not paths or k > 5:
        return None
    # Search profiles in the direction that separates the target from the hull.
    matrix = (ctypes.c_int * (n * n))(
        *(colors.get((min(u, v), max(u, v)), -1) for u in range(n) for v in range(n)))
    caps = [(0, min(size, n - 1)) for size in sizes]
    tried = set(paths)
    while True:
        mix, dual = exact_mixture(target, paths)
        if mix is not None:
            return mix
        score = lambda p: sum(w * x for w, x in zip(dual, p))
        candidates = sorted((p for p in compositions(n - 1, caps)
                             if p not in tried and score(p) > 0), key=score, reverse=True)
        found = False
        for profile in candidates[:32]:
            tried.add(profile)
            if any(oracle(n, k, matrix, (ctypes.c_int * k)(*profile), output, 1_000_000,
                          rng.getrandbits(32)) == 1 for _ in range(4)):
                paths[profile] = list(output)
                found = True
                break
        if not found:
            return None


def thinned_family(n, colors, oracle, rounds=60):
    """Mix random Hamiltonian paths of subgraphs that keep each color with its own
    random density, which spreads the color profiles of the paths found."""
    k = max(colors.values()) + 1
    sizes = [list(colors.values()).count(c) for c in range(k)]
    target = [Fraction((n - 1) * s, len(colors)) for s in sizes]
    output = (ctypes.c_int * n)()
    rng = Random(repr(sorted(colors.items())))
    paths = {}
    for _ in range(rounds):
        keep = [rng.choice((0.0, 0.1, 0.3, 0.6, 1.0)) for _ in range(k)]
        if max(keep) < 1:
            keep[rng.randrange(k)] = 1.0
        kept = {e for e, c in colors.items() if rng.random() < keep[c]}
        matrix = (ctypes.c_int * (n * n))(
            *(0 if (min(u, v), max(u, v)) in kept else -1 for u in range(n) for v in range(n)))
        if oracle(n, 1, matrix, (ctypes.c_int * 1)(n - 1), output, 20_000,
                  rng.getrandbits(32)) != 1:
            continue
        path = list(output)
        profile = [0] * k
        for u, v in zip(path, path[1:]):
            profile[colors[(min(u, v), max(u, v))]] += 1
        if tuple(profile) not in paths:
            paths[tuple(profile)] = path
            mix, _ = exact_mixture(target, paths)
            if mix is not None:
                return mix
    return None


def path_family(n, colors, oracle, bounded=False):
    """Cheap bounded searches first; with bounded=True, never search unboundedly."""
    return (exact_path_family(n, colors, oracle, BUDGETS[:2], revisit=False)[0]
            or thinned_family(n, colors, oracle)
            or sampled_family(n, colors, oracle)
            or exact_path_family(n, colors, oracle, BUDGETS[:-1] if bounded else BUDGETS,
                                 revisit=not bounded)[0])


def load(path):
    text = Path(path).read_text().replace("\\\n", "")
    decoder = json.JSONDecoder()
    start = 0
    while start < len(text):
        if text[start].isspace():
            start += 1
            continue
        group, start = decoder.raw_decode(text, start)
        yield group


def color_data(table, automorphisms, maxes):
    inverse = [row.index(0) for row in table]
    colors = [x for x in range(1, len(table)) if x <= inverse[x]]
    index = {}
    for i, x in enumerate(colors):
        index[x] = index[inverse[x]] = i
    full = (1 << len(colors)) - 1
    outside = []
    for subgroup in maxes:
        inside = set(subgroup)
        outside.append(full & ~sum(1 << i for i, x in enumerate(colors) if x in inside))
    generators = {tuple(index[a[x]] for x in colors) for a in automorphisms}
    identity = tuple(range(len(colors)))
    group, frontier = {identity}, [identity]
    while frontier:
        p = frontier.pop()
        for g in generators:
            q = tuple(g[i] for i in p)
            if q not in group:
                group.add(q)
                frontier.append(q)
    return colors, outside, sorted(group)


def representatives(colors, outside, permutations, binary):
    lines = [f"{len(colors)} {len(outside)} {len(permutations)}",
             " ".join(map(str, outside))] + [" ".join(map(str, p)) for p in permutations]
    result = subprocess.run([str(binary)], input="\n".join(lines), capture_output=True,
                            text=True, check=True)
    labeled = int(result.stderr.split()[-1])
    reps = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
    return reps, labeled


def prepare(job):
    n, i, table, automorphisms, maxes, binary = job
    colors, outside, permutations = color_data(table, automorphisms, maxes)
    reps, labeled = representatives(colors, outside, permutations, binary)
    assert sum(size for _, size in reps) == labeled
    return colors, [mask for mask, _ in reps], labeled


def certify(job):
    n, i, table, colors, masks, oracle_path, bounded = job
    oracle = load_oracle(Path(oracle_path))
    start = time.time()
    families, unresolved = [], []
    for mask in masks:
        generators = [x for j, x in enumerate(colors) if mask >> j & 1]
        edges = {(min(x, row[s]), max(x, row[s])) for x, row in enumerate(table)
                 for s in generators}
        graph = pynauty.Graph(n, adjacency_dict=dict(enumerate(neighbors(n, edges))))
        symmetries = [list(g) for g in pynauty.autgrp(graph)[0]] + table
        edge_colors = {e: j for j, orbit in enumerate(edge_orbits(n, edges, symmetries))
                       for e in orbit}
        began = time.time()
        family = path_family(n, edge_colors, oracle, bounded)
        if time.time() - began > 60:
            print(f"  slow SmallGroup({n},{i}) {generators} {time.time() - began:.0f}s", flush=True)
        if family is None:
            unresolved.append(generators)
            continue
        verify(n, edges, {"generators": symmetries, "paths": family})
        families.append({"generators": generators, "paths": family})
    return n, i, unresolved, families, time.time() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", type=Path, help="output of ExportIrreducibleGroups")
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--enumerator", type=Path, required=True,
                        help="compiled irreducible_sets.c")
    parser.add_argument("--certificates", type=Path)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--skip", nargs="*", default=[], metavar="N,I",
                        help="SmallGroup ids already certified")
    parser.add_argument("--chunk", type=int, default=50, help="orbits per worker job")
    parser.add_argument("--bounded", action="store_true",
                        help="report sets needing an unbounded search as unresolved")
    args = parser.parse_args()
    skip = {tuple(map(int, g.split(","))) for g in args.skip}
    groups = [(n, i, table, automorphisms, maxes, args.enumerator.resolve())
              for n, i, _, table, automorphisms, maxes in load(args.groups) if (n, i) not in skip]
    output = args.certificates.open("w") if args.certificates else None
    stats, jobs = {}, []
    for (n, i, table, *_), (colors, masks, labeled) in zip(groups, map(prepare, groups)):
        stats[n, i] = [len(colors), labeled, len(masks), 0, 0, 0.0]
        for start in range(0, len(masks), args.chunk):
            jobs.append((n, i, table, colors, masks[start:start + args.chunk], str(args.oracle),
                         args.bounded))
    left = Counter((job[0], job[1]) for job in jobs)
    unresolved_total = 0
    with Pool(args.jobs) as pool:
        for n, i, unresolved, families, seconds in pool.imap_unordered(certify, jobs):
            for generators in unresolved:
                print(f"  unresolved SmallGroup({n},{i}) {generators}", flush=True)
            if output:
                for family in families:
                    output.write(json.dumps({"group": [n, i], **family},
                                            separators=(",", ":")) + "\n")
                output.flush()
            stat = stats[n, i]
            stat[3] += len(families)
            stat[4] += len(unresolved)
            stat[5] += seconds
            unresolved_total += len(unresolved)
            left[n, i] -= 1
            if not left[n, i]:
                k, labeled, reps, done, bad, total = stat
                print(f"SmallGroup({n},{i}) colors={k}: {done}/{reps} irreducible "
                      f"orbits ({labeled} labeled sets) {total:.0f}s", flush=True)
    print(f"{sum(s[3] for s in stats.values())} exact certificates; {unresolved_total} "
          f"unresolved; {sum(s[1] for s in stats.values())} labeled irreducible sets")
    if unresolved_total:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
