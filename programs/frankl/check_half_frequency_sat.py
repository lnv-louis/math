"""Write the F9 CNF: a separating half-frequency family that is not a cube."""

import sys

from pysat.card import CardEnc, EncType


def encode(width):
    rows = 1 << width
    top = rows - 1
    clauses = []
    count = rows

    def fresh():
        nonlocal count
        count += 1
        return count

    def x(row):
        return row + 1

    def at_most(lits, k):
        nonlocal count
        enc = CardEnc.atmost(lits, bound=k, top_id=count, encoding=EncType.totalizer)
        count = max(count, enc.nv)
        clauses.extend(enc.clauses)

    clauses.append([x(top)])
    for a in range(rows):
        for b in range(a + 1, rows):
            if a | b not in (a, b):
                clauses.append([-x(a), -x(b), x(a | b)])
    for i in range(width):
        # Rows containing i, plus rows avoiding i that are absent, number at
        # most rows / 2 exactly when at most half of the family contains i.
        at_most([x(s) if s >> i & 1 else -x(s) for s in range(rows)], rows // 2)
    for i in range(width):
        for j in range(i + 1, width):
            clauses.append([x(s) for s in range(rows) if (s >> i ^ s >> j) & 1])
            # Lex-leader for swapping i and j, in increasing row order.
            equal = None
            for s in range(rows):
                if s >> i & 1 and not s >> j & 1:
                    t = s ^ (1 << i) ^ (1 << j)
                    guard = [] if equal is None else [-equal]
                    clauses.append(guard + [-x(s), x(t)])
                    nxt = fresh()
                    clauses.append(guard + [-x(s), nxt])
                    clauses.append(guard + [x(t), nxt])
                    equal = nxt
    clauses.append([-x(s) for s in range(rows)])
    return count, clauses


def main():
    width, path = int(sys.argv[1]), sys.argv[2]
    variables, clauses = encode(width)
    with open(path, "w") as out:
        out.write(f"p cnf {variables} {len(clauses)}\n")
        out.writelines(" ".join(map(str, c)) + " 0\n" for c in clauses)
    print(width, variables, len(clauses))


if __name__ == "__main__":
    main()
