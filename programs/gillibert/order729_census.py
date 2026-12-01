#!/usr/bin/env python3
"""Search or replay saturated-profile coset lifts at order 729."""

import argparse
from collections import Counter
from contextlib import ExitStack
import ctypes
from functools import cache
import gzip
import json
from multiprocessing import Pool
from pathlib import Path

from check_census import require
from order64_census import inverse_colors, subgroups

ALPHABET = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"


def groups(path):
    pending = []
    with path.open() as stream:
        for line in stream:
            if line.startswith("[") and pending:
                yield json.loads("".join(pending))
                pending.clear()
            pending.append(line.replace("\\\n", ""))
    if pending:
        yield json.loads("".join(pending))


def cosets(table, h):
    bits = [0] * len(table)
    count = 0
    for x, bit in enumerate(bits):
        if not bit:
            for y in h:
                bits[table[x][y]] = 1 << count
            count += 1
    return bits, (1 << count) - 1


def transitions(table, d, c):
    return [[table[row[delta]][join] for delta in d for join in c] for row in table]


def third_lower_central(table, inv):
    """The normal closure of [G', generators of G]."""
    close = subgroups(table)
    trivial = frozenset({0})
    made, generators = trivial, []
    for x in range(1, len(table)):
        if x not in made:
            made = close(made, x)
            generators.append(x)

    def commutator(a, b):
        return table[table[table[inv[a]][inv[b]]][a]][b]

    def normal_closure(seeds):
        h = trivial
        for x in seeds:
            if x not in h:
                h = close(h, x)
        while True:
            old = h
            for x in old:
                for g in generators:
                    y = table[table[inv[g]][x]][g]
                    if y not in h:
                        h = close(h, y)
            if h == old:
                return h

    derived = normal_closure(commutator(a, b) for a in generators for b in generators)
    return normal_closure(commutator(a, b) for a in derived for b in generators)


@cache
def endpoint_profiles(table):
    """One endpoint set for every irredundant prefix order, deduplicated.

    Empty endpoint sets mean the block construction did not supply a path.
    """
    inv, colors = inverse_colors(table)
    close = subgroups(table)
    full = frozenset(range(len(table)))
    states = [set() for _ in range(len(table) + 1)]
    for a in colors:
        h = close(frozenset({0}), a)
        states[len(h)].add((h, (a, inv[a])))
    for old in states:
        for h, ds in old:
            if h == full:
                continue
            for c in colors:
                if c in h:
                    continue
                k = close(h, c)
                q = len(k) // len(h)
                if not ds:
                    ends = set()
                elif all(table[table[c][x]][inv[c]] in h for x in h):
                    # Consecutive powers in the cyclic quotient, in either direction.
                    ends = set()
                    for join in (c, inv[c]):
                        last = {0}
                        for _ in range(q - 1):
                            last = {table[table[x][d]][join] for x in last for d in ds}
                        ends.update(table[x][d] for x in last for d in ds)
                else:
                    # Here the index is at most nine: |K| <= 27 and |H| >= 3.
                    bits, _ = cosets(table, h)

                    @cache
                    def visit(x, seen, remaining):
                        if not remaining:
                            return frozenset(table[x][d] for d in ds)
                        ends = set()
                        for d in ds:
                            for join in (c, inv[c]):
                                y = table[table[x][d]][join]
                                if not seen & bits[y]:
                                    ends.update(visit(y, seen | bits[y], remaining - 1))
                        return frozenset(ends)

                    ends = visit(0, bits[0], q - 1)
                    visit.cache_clear()
                states[len(k)].add((k, tuple(sorted(ends))))
    return sorted({tuple(sorted(ds)) for _, ds in states[-1]})


@cache
def load_oracle(path):
    oracle = ctypes.CDLL(path).order729_sweep
    oracle.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_uint16),
                       ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint8),
                       ctypes.c_uint64, ctypes.c_int, ctypes.c_uint32]
    oracle.restype = ctypes.c_int
    return oracle


def sweeper(table, bits, full, h, cs, oracle, effort):
    moves = transitions(table, h, cs)
    width = 2 * len(h)
    depth = full.bit_count() - 1
    matrix = (ctypes.c_uint16 * (len(table) * width))(*(y for row in moves for y in row))
    labels = (ctypes.c_uint8 * len(table))(*(x.bit_length() - 1 for x in bits))
    output = (ctypes.c_uint8 * depth)()
    known = {}

    def search(ends):
        local = {2*d + c: 2*i + c for i, d in enumerate(ends) for c in range(2)}
        allowed = sum(1 << ch for ch in local)
        for subset, word in known.items():
            if subset & allowed == subset:
                return "".join(ALPHABET[local[ch]] for ch in word)
        for seed in range(1, 7):
            if oracle(width, depth, matrix, labels, output, allowed,
                      effort, seed * 0x9E3779B1 % 2**32) == 1:
                word = bytes(output)
                known[sum(1 << ch for ch in set(word))] = word
                return "".join(ALPHABET[local[ch]] for ch in word)
        return None

    return search


def verify(table, bits, full, ds, cs, word):
    require(isinstance(word, str) and len(word) == full.bit_count() - 1,
            "invalid coset word length")
    x, used = 0, bits[0]
    for letter in word:
        d, c = divmod(ALPHABET.index(letter), 2)
        require(d < len(ds), "unavailable displacement")
        x = table[table[x][ds[d]]][cs[c]]
        require(not bits[x] & used, "repeated coset")
        used |= bits[x]
    require(used == full, "incomplete coset cover")


def check_group(job):
    (gid, cl, table, rows), reference, oracle_path, effort = job
    counts = Counter()
    certificates = {}
    inv = [r.index(0) for r in table]
    gamma3 = third_lower_central(table, inv) if table else frozenset()
    require(not table or len(table) == 729 and len(gamma3) > 1, "invalid higher-class table")
    for i, (h, c) in enumerate(rows):
        if len(h) == 81:
            counts["index9"] += 1
            continue
        require(len(h) in (9, 27) and h[0] == 0, "unexpected subgroup")
        if gamma3.issubset(h):
            counts["class_two_quotient"] += 1
            continue
        ix = {x: j for j, x in enumerate(h)}
        small = tuple(tuple(ix[table[x][y]] for y in h) for x in h)
        bits, full = cosets(table, h)
        cs = (c, inv[c])
        if oracle_path is not None:
            search = sweeper(table, bits, full, h, cs, load_oracle(oracle_path), effort)
        all_verified = True
        profiles = endpoint_profiles(small)
        require(bool(profiles), "no generating prefixes")
        for j, ends in enumerate(profiles):
            ds = tuple(h[d] for d in ends)
            key = f"{i}:{j}"
            word = (None if reference is None else reference.get(key)) if oracle_path else reference[key]
            if word is None and oracle_path:
                word = search(ends)
            certificates[key] = word
            if word is None:
                all_verified = False
                counts[f"unresolved{full.bit_count()}"] += 1
            else:
                verify(table, bits, full, ds, cs, word)
                counts[f"verified{full.bit_count()}"] += 1
        counts["pairs_verified" if all_verified else "pairs_unresolved"] += 1
    if oracle_path is None:
        require(certificates == reference, f"extra certificate in group {gid}")
    counts["groups_certified"] += (counts["pairs_unresolved"] == 0)
    return gid, cl, counts, certificates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", type=Path)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("--oracle", type=Path, help="search with this compiled shared library")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--effort", type=int, default=20_000)
    parser.add_argument("--seed-from", type=Path)
    parser.add_argument("--complete", action="store_true", help="require the full higher-class inventory")
    args = parser.parse_args()

    def open_text(path, mode):
        return gzip.open(path, mode) if path.suffix == ".gz" else path.open(mode)

    source = args.seed_from if args.oracle else args.certificates
    stored = None
    if source:
        with open_text(source, "rt") as stream:
            stored = {}
            for g, cs in map(json.loads, stream):
                require(g not in stored, "duplicate certificate group")
                stored[g] = cs
    oracle = str(args.oracle.resolve()) if args.oracle else None
    jobs = ((row, (stored.get(row[0]) if oracle else stored[row[0]]) if stored is not None else None,
             oracle, args.effort) for row in groups(args.groups))
    counts, classes = Counter(), Counter()
    seen = set()
    with ExitStack() as stack:
        output = stack.enter_context(open_text(args.certificates, "wt")) if oracle else None
        if args.jobs == 1:
            results = map(check_group, jobs)
        else:
            pool = stack.enter_context(Pool(args.jobs))
            results = pool.imap(check_group, jobs)
        for gid, cl, group_counts, cs in results:
            require(1 <= gid <= 504 and gid not in seen, "invalid or duplicate group ID")
            seen.add(gid)
            classes[cl] += 1
            counts.update(group_counts)
            if output is not None:
                print(json.dumps([gid, cs], separators=(",", ":")), file=output, flush=True)
                print(gid, cl, dict(group_counts), flush=True)
    if not oracle:
        require(len(seen) == len(stored), "extra certificate groups")
    if args.complete:
        require(classes == {3: 282, 4: 71, 5: 7}, "incomplete higher-class inventory")
    print(len(seen), "higher-class groups;", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
