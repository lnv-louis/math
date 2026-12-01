#!/usr/bin/env python3
"""Certify orbital graphs of non-regular minimal transitive groups.

Every vertex-transitive graph whose automorphism group has no regular subgroup is
an orbital graph of a minimal transitive group that is not regular. Hence these
graphs include every non-Cayley vertex-transitive graph of the given orders.
"""

import argparse
from collections import Counter
import json
from multiprocessing import Pool
from pathlib import Path

import pynauty

from check_census import connected, edge, edge_orbits, neighbors, verify
from search_dihedral_exact import load_oracle
from search_irreducible_cayley import load, path_family


def graphs(path):
    seen = {}
    for n, i, _, generators, classes in load(path):
        classes = [{edge(*e) for e in c} for c in classes]
        for mask in range(1, 1 << len(classes)):
            edges = set().union(*(c for j, c in enumerate(classes) if mask >> j & 1))
            if not connected(n, edges):
                continue
            graph = pynauty.Graph(n, adjacency_dict=dict(enumerate(neighbors(n, edges))))
            key = pynauty.certificate(graph)
            if key not in seen:
                seen[key] = (n, i, mask, sorted(edges))
    return list(seen.values())


def certify(job):
    (n, i, mask, edges), oracle_path, bounded = job
    edges = set(map(tuple, edges))
    graph = pynauty.Graph(n, adjacency_dict=dict(enumerate(neighbors(n, edges))))
    generators = [list(g) for g in pynauty.autgrp(graph)[0]]
    groups = edge_orbits(n, edges, generators)
    colors = {e: j for j, group in enumerate(groups) for e in group}
    family = path_family(n, colors, load_oracle(Path(oracle_path)), bounded)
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
    args = parser.parse_args()
    jobs = [(g, str(args.oracle), args.bounded) for path in args.groups for g in graphs(path)]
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
