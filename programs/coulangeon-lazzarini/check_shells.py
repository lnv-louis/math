#!/usr/bin/env python3
"""Exact shell census for the dimension-ten Coulangeon-Lazzarini witness.

The lattice is 2Z^10 union ((0,1^9) + 2Z^10).  This checker uses only
integer arithmetic and asserts both the vector shapes and the first and
second moments of the first three nonempty shells.
"""

from collections import Counter
from math import isqrt


def parity_vectors(dim, radius2, first_parity, tail_parity):
    """Generate vectors of the requested squared norm and coordinate parities."""
    parities = (first_parity,) + (tail_parity,) * (dim - 1)

    def go(i, remaining):
        if i == dim:
            if remaining == 0:
                yield ()
            return
        bound = isqrt(remaining)
        for value in range(-bound, bound + 1):
            if value % 2 == parities[i]:
                for rest in go(i + 1, remaining - value * value):
                    yield (value,) + rest

    return go(0, radius2)


def shell(dim, radius2):
    return list(parity_vectors(dim, radius2, 0, 0)) + list(
        parity_vectors(dim, radius2, 0, 1)
    )


def moments(vectors, dim):
    first = [sum(v[i] for v in vectors) for i in range(dim)]
    diagonal = [sum(v[i] * v[i] for v in vectors) for i in range(dim)]
    offdiag = Counter(
        (i, j)
        for i in range(dim)
        for j in range(dim)
        if i != j
        for v in vectors
        if v[i] * v[j] != 0
    )
    offdiag_sums = {
        key: sum(v[key[0]] * v[key[1]] for v in vectors) for key in offdiag
    }
    return first, diagonal, offdiag_sums


def main():
    dim = 10
    shells = {r: shell(dim, r) for r in (4, 8, 9)}

    assert len(shells[4]) == 20
    assert all(sorted(abs(x) for x in v) == [0] * 9 + [2] for v in shells[4])

    assert len(shells[8]) == 180
    assert all(sorted(abs(x) for x in v) == [0] * 8 + [2, 2] for v in shells[8])

    assert len(shells[9]) == 512
    assert all(v[0] == 0 and all(abs(x) == 1 for x in v[1:]) for v in shells[9])

    expected = {
        4: [8] * 10,
        8: [144] * 10,
        9: [0] + [512] * 9,
    }
    for radius2, vectors in shells.items():
        first, diagonal, offdiag_sums = moments(vectors, dim)
        assert first == [0] * dim
        assert not any(offdiag_sums.values())
        assert diagonal == expected[radius2]
        print(f"norm^2 {radius2}: {len(vectors)} vectors, diagonal {diagonal}")

    # There are no other positive lattice squared norms below 9:
    # even vectors have norm squared divisible by 4, while a vector in the
    # odd tail coset has nine odd coordinates and hence norm squared at least 9.
    print("no positive shell norms below 9 other than 4 and 8")


if __name__ == "__main__":
    main()
