#!/usr/bin/env python3
"""Periodic sweep words for the portable order-729 records. Standard library only.

usage: python3 order729_periodic_search.py [bundle] [--ids 95,307] [--budget N] [--jobs N]
(the bundle defaults to order729_portable.jsonl.gz next to this script)

A sweep word for (H, c, ends) is periodic if it is u u u ... cut to length
[G:H]-1 for a block u of length L. For one profile the search tries, in order,

  endpoint subsets: every 2-subset, every 4-subset, then all of ends
                    (just ends when there are at most two);
  periods:          L = 1, 3, 9 for each subset in turn, then, at index 81,
                    L = 27 for each subset in turn;

and for each (subset, L) runs a depth-first search over blocks whose own L
transitions reach distinct cosets, testing each complete block by replaying the
whole word. A (subset, L) is abandoned after `--budget` tested blocks. Letters
are tried in the order of the endpoints in the record's listing of H, c before
c^-1. The first word found is returned.

Run on the bundle, the script repeats this search on every stored profile whose
word is periodic with L < [G:H]-1 and reports whether the same word comes back.
Every word it prints was replayed by order729_portable_check.check_word. This
is a search aid, not a checker: a profile for which it finds nothing is not
shown to have no sweep.
"""
import argparse, gzip, json
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path

from order729_portable_check import ALPHABET, N, build_table, check_word

PERIODS = (1, 3, 9, 27)


def period(word):
    """Least L in PERIODS, below the word length, with word = u u u ... cut; else None."""
    for L in PERIODS:
        if L < len(word) and all(word[t] == word[t % L] for t in range(len(word))):
            return L
    return None


class Row:
    def __init__(self, table, inv, H, c):
        self.H, self.c = H, c
        self.place = {x: j for j, x in enumerate(H)}
        self.depth = N // len(H) - 1
        self.coset = [None] * N
        count = 0
        for x in range(N):
            if self.coset[x] is None:
                for y in H:
                    self.coset[table[x][y]] = count
                count += 1
        joins = (c, inv[c])
        self.step = {d: [[table[table[x][d]][j] for x in range(N)] for j in joins] for d in H}

    def blocks(self, letters, L, budget):
        """First block of length L over `letters` whose periodic word is a sweep, or None."""
        coset, depth = self.coset, self.depth
        moves = [self.step[d][s] for d, s in letters]
        block = [0] * L
        left = [budget]

        def sweeps():
            x, seen = 0, {coset[0]}
            for t in range(depth):
                x = moves[block[t % L]][x]
                if coset[x] in seen:
                    return False
                seen.add(coset[x])
            return True

        def extend(x, seen, d):
            if left[0] <= 0:
                return False
            if d == L:
                left[0] -= 1
                return sweeps()
            for a, move in enumerate(moves):
                y = move[x]
                if coset[y] not in seen:
                    block[d] = a
                    seen.add(coset[y])
                    if extend(y, seen, d + 1):
                        return True
                    seen.discard(coset[y])
                    if left[0] <= 0:
                        return False
            return False

        return list(block) if extend(0, {coset[0]}, 0) else None

    def search(self, ends, budget):
        """(L, endpoints used, word) for the first periodic sweep word found, or None."""
        ordered = sorted(ends, key=self.place.get)
        subsets = [tuple(ordered)]
        if len(ordered) > 2:
            subsets = [s for r in (2, 4) for s in combinations(ordered, r)] + subsets
        tries = [(L, sub) for sub in subsets for L in PERIODS[:3]]
        if self.depth == 80:
            tries += [(PERIODS[3], sub) for sub in subsets]
        local = {d: j for j, d in enumerate(ends)}
        for L, sub in tries:
            letters = [(d, s) for d in sub for s in (0, 1)]
            block = self.blocks(letters, L, budget)
            if block is not None:
                text = [ALPHABET[2 * local[letters[a][0]] + letters[a][1]] for a in block]
                return L, len(sub), "".join(text[t % L] for t in range(self.depth))
        return None


def rerun(args):
    line, budget = args
    rec = json.loads(line)
    table = build_table(rec["gens"])
    inv = [row.index(0) for row in table]
    out = {"id": rec["id"], "periodic": 0, "same": 0, "other": 0, "none": 0, "periods": {}}
    for row in rec["rows"]:
        if row["rule"] != "sweeps":
            continue
        ctx = None
        for p in row["profiles"]:
            L = period(p["word"])
            if L is None:
                continue
            ctx = ctx or Row(table, inv, row["H"], row["c"])
            out["periodic"] += 1
            found = ctx.search(p["ends"], budget)
            if found is None:
                out["none"] += 1
                continue
            check_word(table, inv, row["H"], row["c"], p["ends"], found[2])
            same = found[2] == p["word"]
            out["same" if same else "other"] += 1
            key = f"{N // len(row['H'])}:{found[0]}"
            out["periods"][key] = out["periods"].get(key, 0) + 1
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("bundle", nargs="?", default=str(Path(__file__).with_name("order729_portable.jsonl.gz")))
    ap.add_argument("--ids", help="comma-separated record ids (default: all)")
    ap.add_argument("--budget", type=int, default=200000, help="tested blocks per (subset, period)")
    ap.add_argument("--jobs", type=int, default=1)
    a = ap.parse_args()
    ids = set(map(int, a.ids.split(","))) if a.ids else None
    with gzip.open(a.bundle, "rt") as f:
        lines = [l for l in f if l.strip() and (ids is None or json.loads(l)["id"] in ids)]
    total = {"periodic": 0, "same": 0, "other": 0, "none": 0}
    with Pool(a.jobs) as pool:
        for r in pool.imap(rerun, [(l, a.budget) for l in lines]):
            if r["periodic"]:
                print(json.dumps(r), flush=True)
            for k in total:
                total[k] += r[k]
    print(f"{len(lines)} records; stored periodic words {total['periodic']}: search returns the same word "
          f"{total['same']}, another verified periodic word {total['other']}, nothing within budget {total['none']}")


if __name__ == "__main__":
    main()
