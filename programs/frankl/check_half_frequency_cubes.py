"""Write the F10 cubes: the F9 CNF plus small-row clauses, split by rows.

The base CNF adds two consequences of SmallRows.lean to the F9 encoding:
no singleton rows (they reduce to one fewer point) and, for each pair row
{a, b}, every row Y containing it has Y \\ {a, b} in the family. The cubes
fix the first present pair row; if there is none, the first present
triple row; the last cube has no rows of size one to three. Every
assignment satisfies exactly one cube.
"""

import itertools
import os
import sys

from check_half_frequency_sat import encode


def rows_of_size(width, k):
    return [sum(1 << i for i in c) for c in itertools.combinations(range(width), k)]


def base(width):
    variables, clauses = encode(width)
    rows = 1 << width
    clauses += [[-(1 << i) - 1] for i in range(width)]
    for p in rows_of_size(width, 2):
        clauses += [[-p - 1, -y - 1, (y ^ p) + 1] for y in range(rows) if y & p == p]
    return variables, clauses


def cubes(width):
    pairs, triples = rows_of_size(width, 2), rows_of_size(width, 3)
    for j, p in enumerate(pairs):
        yield [-r - 1 for r in pairs[:j]] + [p + 1]
    absent = [-r - 1 for r in pairs]
    for j, t in enumerate(triples):
        yield absent + [-r - 1 for r in triples[:j]] + [t + 1]
    yield absent + [-r - 1 for r in triples]


def main():
    width, outdir = int(sys.argv[1]), sys.argv[2]
    variables, clauses = base(width)
    body = "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
    os.makedirs(outdir, exist_ok=True)
    total = 0
    for k, units in enumerate(cubes(width)):
        with open(os.path.join(outdir, f"c{k:02d}.cnf"), "w") as out:
            out.write(f"p cnf {variables} {len(clauses) + len(units)}\n")
            out.write(body + "".join(f"{u} 0\n" for u in units))
        total += 1
    print(width, variables, len(clauses), total)


if __name__ == "__main__":
    main()
