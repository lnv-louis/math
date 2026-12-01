#!/usr/bin/env python3
"""Replay index-27 coset lifts for groups of order 243."""

import argparse
import json
from pathlib import Path


def groups(data):
    data = data.replace("\\\n", "")
    decoder = json.JSONDecoder()
    pos = 0
    while (pos := next((j for j in range(pos, len(data)) if not data[j].isspace()), None)) is not None:
        group, pos = decoder.raw_decode(data, pos)
        yield group


def endpoints(table, h):
    """Endpoint sets sufficient for each ordered cyclic-block profile on H."""
    powers = {g: {0, g, table[g][g]} for g in h if g}
    units = {g for g in powers if table[g][table[g][g]] != 0}
    if units:
        return sorted({tuple(sorted((g, table[g].index(0)))) for g in units})
    return sorted({tuple(sorted(set(h) - line)) for line in powers.values()})


def coset_bits(table, h):
    bits = [0] * len(table)
    count = 0
    for g in range(len(table)):
        if not bits[g]:
            for x in h:
                bits[table[g][x]] = 1 << count
            count += 1
    return bits


def verify(table, bits, displacements, c, word):
    if len(word) != 26:
        raise ValueError("expected a word of length 26")
    g, seen = 0, bits[0]
    cinv = table[c].index(0)
    for letter in word:
        d, sign = divmod(int(letter, 16), 2)
        if d >= len(displacements):
            raise ValueError("displacement not available for this profile")
        g = table[table[g][displacements[d]]][cinv if sign else c]
        if bits[g] & seen:
            raise ValueError("coset visited twice")
        seen |= bits[g]
    if seen.bit_count() != 27:
        raise ValueError("not all cosets visited")


def check_census(data, certificates):
    records = json.loads(certificates.read_text())
    found = 0
    for i, _, table, rows in groups(data):
        for row, (h, c) in enumerate(rows):
            if len(h) != 9:
                continue
            bits = coset_bits(table, h)
            for j, ds in enumerate(endpoints(table, h)):
                key = f"{i}:{row}:{j}"
                try:
                    verify(table, bits, ds, c, records.pop(key))
                except (KeyError, ValueError) as exc:
                    raise ValueError(f"invalid or missing certificate {key}") from exc
                found += 1
    if records:
        raise ValueError(f"{len(records)} certificates unused")
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", type=Path)
    parser.add_argument("certificates", type=Path)
    args = parser.parse_args()
    print(f"{check_census(args.groups.read_text(), args.certificates)} verified index-27 lifts")


if __name__ == "__main__":
    main()
