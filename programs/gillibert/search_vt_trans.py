#!/usr/bin/env python3
"""Certify orbital graphs of non-regular minimal transitive groups.

Every vertex-transitive graph whose automorphism group has no regular subgroup is
an orbital graph of a minimal transitive group that is not regular. Hence these
graphs include every non-Cayley vertex-transitive graph of the given orders.
"""

import argparse
from collections import Counter
from functools import lru_cache
import json
from multiprocessing import Pool
from pathlib import Path

import pynauty

from check_census import connected, edge, edge_orbits, neighbors, verify
from search_dihedral_exact import load_oracle
from search_irreducible_cayley import load, path_family, thinned_family


def connectivity_masks(n, classes):
    """A union of pair orbits of one transitive group is connected iff it
    meets every returned mask.

    Components containing 0 are blocks. An orbit internal to such a block
    is internal to any larger block containing it, by transitivity within
    the larger block. Thus we can retain all internal orbits while adding
    one boundary orbit at a time to enumerate the proper components.
    """
    full = (1 << n) - 1
    rows = [[sum(1 << v for v in row) for row in neighbors(n, edges)]
            for edges in classes]

    def closure(component, selected):
        pending = component
        while pending:
            bit = pending & -pending
            pending ^= bit
            for i in selected:
                added = rows[i][bit.bit_length() - 1] & ~component
                component |= added
                pending |= added
        return component

    seen = {1}
    components = [1]
    outside = []
    for component in components:
        boundary = [i for i, row in enumerate(rows)
                    if any(component >> v & 1 and row[v] & ~component for v in range(n))]
        inside = sorted(set(range(len(rows))) - set(boundary))
        for i in boundary:
            expanded = closure(component, [i, *inside])
            if expanded != full and expanded not in seen:
                seen.add(expanded)
                components.append(expanded)
        outside.append(sum(1 << i for i in boundary))
    return minimal_masks(outside)


def minimal_masks(masks):
    minimal = []
    for mask in sorted(set(masks), key=int.bit_count):
        if not any(mask & other == other for other in minimal):
            minimal.append(mask)
    return minimal


@lru_cache(maxsize=8)
def upward_steps(k):
    full = (1 << (1 << k)) - 1
    return [(1 << i, full // ((1 << (1 << i)) + 1)) for i in range(k)]


def upward_closure(k, masks):
    """Encode the upward closure as an integer with bit m for orbit mask m."""
    seeds = bytearray(((1 << k) + 7) // 8)
    for mask in masks:
        seeds[mask // 8] |= 1 << (mask % 8)
    closure = int.from_bytes(seeds, "little")
    for shift, low in upward_steps(k):
        closure |= (closure & low) << shift
    return closure


def essential_masks(n, classes):
    """Enumerate connected unions with an orbit whose deletion disconnects."""
    minimal = [0]
    for outside in connectivity_masks(n, classes):
        extended = []
        for mask in minimal:
            if mask & outside:
                extended.append(mask)
            else:
                bits = outside
                while bits:
                    bit = bits & -bits
                    extended.append(mask | bit)
                    bits ^= bit
        minimal = minimal_masks(extended)
    k = len(classes)
    connected_masks = upward_closure(k, minimal)
    essential = 0
    for shift, low in upward_steps(k):
        essential |= (low & ~connected_masks) << shift
    remaining = (connected_masks & essential).to_bytes(((1 << k) + 7) // 8, "little")
    return (8 * i + j for i, byte in enumerate(remaining) if byte
            for j in range(8) if byte >> j & 1)


def graphs(path, essential_only=False):
    seen = {}
    for n, i, _, generators, classes in load(path):
        classes = [{edge(*e) for e in c} for c in classes]
        masks = essential_masks(n, classes) if essential_only else range(1, 1 << len(classes))
        for mask in masks:
            edges = set().union(*(c for j, c in enumerate(classes) if mask >> j & 1))
            if not essential_only and not connected(n, edges):
                continue
            graph = pynauty.Graph(n, adjacency_dict=dict(enumerate(neighbors(n, edges))))
            key = pynauty.certificate(graph)
            if key not in seen:
                seen[key] = (n, i, mask, sorted(edges))
    return list(seen.values())


def certify(job):
    (n, i, mask, edges), oracle_path, bounded, retry_thinning = job
    edges = set(map(tuple, edges))
    graph = pynauty.Graph(n, adjacency_dict=dict(enumerate(neighbors(n, edges))))
    generators = [list(g) for g in pynauty.autgrp(graph)[0]]
    groups = edge_orbits(n, edges, generators)
    colors = {e: j for j, group in enumerate(groups) for e in group}
    oracle = load_oracle(Path(oracle_path))
    family = path_family(n, colors, oracle, bounded)
    if family is None and retry_thinning:
        family = thinned_family(n, colors, oracle, rounds=retry_thinning)
    if family is None:
        return n, i, mask, None
    record = {"id": f"T{n}.{i}.{mask}", "generators": generators, "paths": family}
    verify(n, edges, record)
    return n, i, mask, record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", type=Path, nargs="+", help="outputs of ExportMinTrans")
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--certificates", type=Path)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--bounded", action="store_true",
                        help="report graphs needing an unbounded search as unresolved")
    parser.add_argument("--essential-only", action="store_true",
                        help="use the spanning-subgraph cover by single-orbit deletions")
    parser.add_argument("--retry-thinning", type=int, default=0, metavar="ROUNDS",
                        help="retry unresolved graphs with this many thinned-subgraph samples")
    args = parser.parse_args()
    jobs = [(g, str(args.oracle), args.bounded, args.retry_thinning)
            for path in args.groups for g in graphs(path, args.essential_only)]
    print("candidate graphs by order:", sorted(Counter(g[0][0] for g in jobs).items()),
          flush=True)
    tally, unresolved = Counter(), []
    output = args.certificates.open("w") if args.certificates else None
    with Pool(args.jobs) as pool:
        for n, i, mask, record in pool.imap_unordered(certify, jobs):
            if record is None:
                unresolved.append((n, i, mask))
                print(f"unresolved T{n}.{i}.{mask}", flush=True)
                continue
            tally[n] += 1
            if output:
                output.write(json.dumps(record, separators=(",", ":")) + "\n")
    print("certified graphs by order:", sorted(tally.items()))
    print(f"{sum(tally.values())} certified; {len(unresolved)} unresolved")
    if unresolved:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
