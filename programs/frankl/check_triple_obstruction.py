"""F13 graveyard witness: a lone triple row cannot be subtracted.

Points: a, b, c = 0, 1, 2 and three blocks D_a, D_b, D_c of three points.
Rows: Z + S for Z a union of blocks and S a subset of the letters whose
blocks Z contains; Z + {a,b,c} for every such Z; and (D - x) + {a,b,c}
for one point x of D_a.
"""
import itertools

P = 0b111
blocks = [0b111 << 3, 0b111 << 6, 0b111 << 9]
D = sum(blocks)
F = set()
for pick in itertools.product((0, 1), repeat=3):
    Z = sum(b for b, t in zip(blocks, pick) if t)
    letters = [i for i in range(3) if pick[i]]
    for r in range(len(letters) + 1):
        for S in itertools.combinations(letters, r):
            F.add(Z | sum(1 << i for i in S))
    F.add(Z | P)
Y0 = D & ~(1 << 3)
F.add(Y0 | P)

assert all(x | y in F for x in F for y in F), "union-closed"
assert P in F and 0 in F
assert not any(bin(x).count("1") in (1, 2) for x in F), "no singleton or pair row"
counts = [sum(1 for x in F if x >> i & 1) for i in range(12)]
assert all(2 * counts[i] <= len(F) for i in range(3)), "a, b, c at most half"
Y = Y0 | P
assert Y in F and Y & P == P and Y & ~P not in F, "Y - p is missing"
n = [0] * 4
for x in F:
    n[bin(x & P).count("1")] += 1
print("rows", len(F), "counts", counts)
print("trace sizes n_0..n_3", n, "; sum (2j-3) n_j =", sum((2 * j - 3) * n[j] for j in range(4)))
print("row", sorted(i for i in range(12) if Y >> i & 1), "contains the triple, but removing it leaves the family")
