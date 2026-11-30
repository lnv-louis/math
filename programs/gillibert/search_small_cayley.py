#!/usr/bin/env python3
"""Census non-Iwasawa small groups and search for exact fair Cayley families."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

from check_census import connected, edge, orbits, verify
from search_dihedral_exact import exact_path_family, load_oracle


def small_groups(max_order, path_order):
    script = Path(__file__).with_name("cayley_groups.g").resolve()
    command = f"Read({json.dumps(str(script))});; ExportCayleyGroups({max_order}, {path_order});; QUIT;"
    result = subprocess.run(["gap", "-q", "-b", "-T", "-c", command],
                            capture_output=True, text=True)
    if result.returncode or result.stderr:
        raise RuntimeError(result.stderr or f"GAP exited with {result.returncode}")
    decoder = json.JSONDecoder()
    remaining = result.stdout.lstrip()
    while remaining:
        group, end = decoder.raw_decode(remaining)
        yield group
        remaining = remaining[end:].lstrip()


def inverse_colors(table):
    return tuple(i for i in range(1, len(table)) if i <= table[i].index(0))


def representatives(table, automorphisms):
    colors = inverse_colors(table)
    index = {x: i for i, x in enumerate(colors)}
    moves = []
    for g in automorphisms:
        weights = [1 << index[min(g[x], table[g[x]].index(0))] for x in colors]

        def move(mask, weights=weights):
            result = 0
            while mask:
                low = mask & -mask
                result |= weights[low.bit_length() - 1]
                mask ^= low
            return result

        moves.append(move)
    for orbit in orbits(range(1, 1 << len(colors)), moves):
        yield tuple(x for i, x in enumerate(colors) if orbit[0] >> i & 1), len(orbit)


def cayley_edges(table, generators):
    return {edge(x, row[s]): i
            for x, row in enumerate(table) for i, s in enumerate(generators)}


def check_family(table, colors, family):
    return verify(len(table), set(colors), {"generators": table, "paths": family})


def search(groups, oracle):
    checked = sets = unresolved = 0
    for n, i, witness, table, automorphisms in groups:
        if not table:
            continue
        total = covered = labeled = 0
        for generators, multiplicity in representatives(table, automorphisms):
            colors = cayley_edges(table, generators)
            if not connected(n, colors):
                continue
            total += 1
            labeled += multiplicity
            family, _ = exact_path_family(n, colors, oracle)
            if family is None:
                print(f"No certificate for SmallGroup({n},{i}): {generators}", flush=True)
                unresolved += 1
                continue
            check_family(table, colors, family)
            covered += 1
        print(f"SmallGroup({n},{i}) witness={witness}: {covered}/{total} orbits "
              f"({labeled} labeled sets)", flush=True)
        checked += covered
        sets += labeled
    print(f"{checked} exact certificates; {unresolved} unresolved; {sets} labeled sets")
    if unresolved:
        raise SystemExit(1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=64)
    parser.add_argument("--path-order", type=int, default=21,
                        help="search for paths through this order (0 for classification only)")
    parser.add_argument("--oracle", type=Path, help="compiled search_dihedral_exact.c")
    args = parser.parse_args()
    if not 2 <= args.max_order <= 64 or not 0 <= args.path_order <= args.max_order:
        parser.error("require 2 <= max order <= 64 and 0 <= path order <= max order")
    if args.path_order and args.oracle is None:
        parser.error("path search requires --oracle")
    groups = list(small_groups(args.max_order, args.path_order))
    print("Groups failing G10 by order:", sorted(Counter(row[0] for row in groups).items()),
          flush=True)
    if args.path_order:
        search(groups, load_oracle(args.oracle))


if __name__ == "__main__":
    main()
