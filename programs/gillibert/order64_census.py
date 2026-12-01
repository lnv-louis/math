#!/usr/bin/env python3
"""Check the nonnormal deletion cases for fair traversal at order 64."""

import argparse
from collections import Counter
import ctypes
from functools import cache
from hashlib import sha256
from itertools import combinations, islice
import json
from multiprocessing import Pool
from pathlib import Path
import re

import pynauty

from check_census import edge, edge_orbits, neighbors, require, verify
from search_dihedral_exact import exact_path_family, load_oracle
from search_irreducible_cayley import thinned_family


def subgroups(table):
    def extend(h, c):
        pending = list(h)
        seen = set(h)
        for x in pending:
            y = table[x][c]
            if y not in seen:
                new = [table[y][z] for z in h]
                pending.extend(new)
                seen.update(new)
        return frozenset(seen)

    return cache(extend)


def inverse_colors(table):
    inverse = [row.index(0) for row in table]
    return inverse, [x for x in range(1, len(table)) if x <= inverse[x]]


def graph_edges(table, colors):
    return {edge(x, row[c]) for x, row in enumerate(table) for c in colors}


def coset_lift(table, h, d, c, inverse):
    """Find coset starts for copies of a path of displacement d or its reverse."""
    n = len(table)
    coset = [-1] * n
    count = 0
    for x in range(n):
        if coset[x] == -1:
            for y in h:
                coset[table[x][y]] = count
            count += 1
    ds = sorted({d, inverse[d]})
    cs = sorted({c, inverse[c]})
    moves = [sorted({table[table[x][t]][s] for t in ds for s in cs}) for x in range(n)]
    full = (1 << count) - 1
    budget = 50_000

    @cache
    def walk(x, used):
        nonlocal budget
        if used == full:
            return (x,)
        if budget == 0:
            return ()
        budget -= 1
        for y in moves[x]:
            bit = 1 << coset[y]
            if not used & bit:
                suffix = walk(y, used | bit)
                if suffix:
                    return (x, *suffix)
        return ()

    starts = walk(0, 1)
    if starts:
        require(len(starts) == count and len({table[x][y] for x in starts for y in h}) == n,
                "invalid coset cover")
        require(all(y in moves[x] for x, y in zip(starts, starts[1:])), "invalid coset join")
    return starts


def pair_graph(n, edges, allowed):
    if allowed is None:
        return pynauty.Graph(n, adjacency_dict=dict(enumerate(neighbors(n, edges))))
    combined = edges | {(u + n, v + n) for u, v in allowed} | {(u, u + n) for u in range(n)}
    return pynauty.Graph(2 * n, adjacency_dict=dict(enumerate(neighbors(2 * n, combined))),
                        vertex_coloring=[set(range(n)), set(range(n, 2 * n))])


def key(n, edges, allowed):
    return (n, allowed is not None, pynauty.certificate(pair_graph(n, edges, allowed)))


def certificate(task):
    k, n, edges, allowed, oracle_path = task
    graph = pair_graph(n, edges, allowed)
    symmetries = [p[:n] for p in pynauty.autgrp(graph)[0]]
    if allowed is None:
        oracle = load_oracle(oracle_path)
    else:
        ends = sum(1 << v for u, v in allowed if u == 0)
        if not ends:
            return k, None
        constrained = ctypes.CDLL(str(oracle_path)).path_with_profile_ends
        constrained.argtypes = load_oracle(oracle_path).argtypes + [ctypes.c_uint64]
        constrained.restype = ctypes.c_int

        def oracle(*args):
            return constrained(*args, ends)

    orbit_of = {e: i for i, group in enumerate(edge_orbits(n, edges, symmetries))
                for e in group}
    family = (thinned_family(n, orbit_of, oracle)
              or exact_path_family(n, orbit_of, oracle, (2_000, 20_000), revisit=False)[0])
    if family is None:
        return k, None
    verify(n, edges, {"generators": symmetries, "paths": family})
    if allowed is not None:
        require(all(p[0] == 0 and edge(0, p[-1]) in allowed for _, p in family),
                "forbidden endpoint")
        require(all({edge(p[u], p[v]) for u, v in allowed} == allowed for p in symmetries),
                "automorphism does not preserve the endpoint relation")
    return k, sha256(json.dumps([sorted(edges), sorted(allowed or []), symmetries, family],
                                separators=(",", ":")).encode()).hexdigest()


@cache
def inside_sets(table):
    _, inside = inverse_colors(table)
    close = subgroups(table)
    full = frozenset(range(len(table)))
    sets = []
    for r in range(1, len(inside) + 1):
        for s in combinations(inside, r):
            made = frozenset({0})
            for c in s:
                if c not in made:
                    made = close(made, c)
            if made == full:
                sets.append(s)
    return sets


def read_groups(path):
    data = re.sub(r"\\\n", "", path.read_text())
    decoder = json.JSONDecoder()
    pos = 0
    while pos < len(data):
        if data[pos].isspace():
            pos += 1
        else:
            group, pos = decoder.raw_decode(data, pos)
            yield group


def run(groups, jobs, oracle):
    records = []
    tasks = {}
    templates = {}
    ncases = 0
    for i, table, pairs in groups:
        known = 0
        reduced = []
        inverse, _ = inverse_colors(table)
        close = subgroups(table)
        digest = sha256(json.dumps(table, separators=(",", ":")).encode())
        for hs, outside in pairs:
            h = frozenset(hs)
            local = {x: j for j, x in enumerate(hs)}
            small = tuple(tuple(local[table[x][y]] for y in hs) for x in hs)
            for c in outside:
                require(len(close(h, c)) == len(table), "not a generating pair")
                walks = [(d, coset_lift(table, h, hs[d], c, inverse))
                         for d in range(1, len(hs))]
                good = tuple(d for d, walk in walks if walk)
                digest.update(json.dumps([hs, c, walks], separators=(",", ":")).encode())
                if len(good) == len(hs) - 1:
                    known += 1
                    continue
                template = (small, good)
                if template not in templates:
                    cases = []
                    allowed = {edge(x, row[d]) for x, row in enumerate(small) for d in good}
                    for s in inside_sets(small):
                        k = None
                        if allowed:
                            edges = graph_edges(small, s)
                            k = key(len(hs), edges, allowed)
                            tasks.setdefault(k, (k, len(hs), edges, allowed, oracle))
                        cases.append((s, k))
                    templates[template] = cases
                ncases += len(templates[template])
                reduced.append((hs, c, template))
        records.append((i, table, known, reduced, digest))
    print(f"{len(records)} groups; {ncases} constrained cases; "
          f"{len(tasks)} distinct endpoint problems", flush=True)
    with Pool(jobs) as pool:
        hashes = dict(pool.imap_unordered(certificate, tasks.values(), chunksize=10))
        tasks = {}
        fallbacks = {}
        for i, table, _, reduced, _ in records:
            for hs, c, template in reduced:
                for s, k in templates[template]:
                    if hashes.get(k) is None:
                        lifted = tuple(hs[x] for x in s)
                        edges = graph_edges(table, (*lifted, c))
                        k2 = key(len(table), edges, None)
                        tasks.setdefault(k2, (k2, len(table), edges, None, oracle))
                        fallbacks[i, c, lifted] = k2
        print(f"{len(fallbacks)} fallback cases; {len(tasks)} distinct graphs", flush=True)
        hashes.update(pool.imap_unordered(certificate, tasks.values(), chunksize=10))
    for i, _, known, reduced, digest in records:
        direct, unresolved = 0, []
        checked = 0
        for hs, c, template in reduced:
            for s, k in templates[template]:
                checked += 1
                lifted = tuple(hs[x] for x in s)
                k2 = fallbacks.get((i, c, lifted))
                proof = hashes.get(k2 or k)
                if proof is None:
                    unresolved.append((c, lifted))
                else:
                    direct += k2 is not None
                    digest.update(bytes((len(s), c, *lifted)) + bytes.fromhex(proof))
        yield i, known, checked, direct, len(unresolved), digest.hexdigest(), unresolved[:3]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", type=Path)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--last", type=int, default=267)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    groups = list(islice(read_groups(args.groups), args.first - 1, args.last))
    require([g[0] for g in groups] == list(range(args.first, args.last + 1)),
            "missing, duplicate or unordered group identifiers")
    unresolved = 0
    with args.report.open("w") as out:
        for record in run(groups, args.jobs, args.oracle.resolve()):
            unresolved += record[4]
            print(json.dumps(record, separators=(",", ":")), file=out, flush=True)
    print(f"{unresolved} unresolved cases", flush=True)
    require(unresolved == 0, "incomplete order-64 census")


if __name__ == "__main__":
    main()
