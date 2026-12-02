"""Residual-refined profiles. For a nonsolvable G of order n with solvable residual F = G^(oo),
every subgroup index is h*l with h | n/|F| and l a subgroup index of F (index multiplicativity).
Run the profile search restricted to that superset A(n, F), for every perfect F with |F| | n.
Usage: python3 -B refine.py n [n ...]
"""
import sys
from fractions import Fraction
import profiles as P
from perfect_idx import IDX  # GAP output (perfect_idx.g), next to this file


def search(allowed):
    divs = sorted(allowed)
    suffix = [Fraction(0)] * (len(divs) + 1)
    for i in range(len(divs) - 1, -1, -1):
        suffix[i] = suffix[i + 1] + Fraction(1, divs[i])
    out = []

    def rec(i, D, rem):
        if rem == 0:
            out.append(tuple(D))
            return
        for j in range(i, len(divs)):
            d = divs[j]
            if suffix[j] < rem:
                return
            if Fraction(1, d) > rem or P.bad_new(D, d):
                continue
            rec(j + 1, D + [d], rem - Fraction(1, d))

    rec(0, [], Fraction(1))
    return out


if __name__ == "__main__":
  for n in map(int, sys.argv[1:]):
    for (m, i), idx in sorted(IDX.items()):
        if n % m:
            continue
        r = n // m
        A = {h * l for h in range(1, r + 1) if r % h == 0 for l in idx if h * l >= 3}
        L = search(A)
        print(n, "F=", (m, i), "r=", r, "|A|=", len(A), "profiles:", len(L),
              L[:2] if L else "")
