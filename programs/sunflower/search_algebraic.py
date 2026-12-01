#!/usr/bin/env python3
"""Test width-five families from finite-plane lines and polynomial graphs."""

import argparse
from functools import reduce
from itertools import product

from search_lns import optimize, verify
from search_orbits import field_operations
from search_spread import mask


def projective_lines(order):
    add, multiply, _ = field_operations(order)
    vectors = tuple(
        (0,) * i + (1,) + tail for i in range(3) for tail in product(range(order), repeat=2 - i)
    )
    return tuple(
        mask(i for i, point in enumerate(vectors)
             if reduce(add, (multiply(a, x) for a, x in zip(line, point)), 0) == 0)
        for line in vectors
    )


def polynomial_graphs(degree):
    return tuple(
        mask(5 * x + sum(c * x**i for i, c in enumerate(coefficients)) % 5 for x in range(5))
        for coefficients in product(range(5), repeat=degree + 1)
    )


def affine_lines():
    return polynomial_graphs(1) + tuple(mask(range(5 * x, 5 * x + 5)) for x in range(5))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--budget", type=float, default=5, help="CP-SAT deterministic time per case")
    args = parser.parse_args()
    if not args.budget > 0:
        parser.error("require positive budget")
    for label, ground, pool in (
        ("PG(2,4) lines", 21, projective_lines(4)),
        ("AG(2,5) lines", 25, affine_lines()),
        ("quadratic graphs over F5", 25, polynomial_graphs(2)),
    ):
        for intersecting in (False, True):
            witness, status = optimize((), pool, frozenset(), intersecting, args.budget)
            verify(witness, 5, ground, intersecting)
            mode = "intersecting" if intersecting else "all"
            target = 101 if intersecting else 317
            print(f"{label}: v={ground} mode={mode} candidates={len(pool)} "
                  f"checked best={len(witness)} target={target} {status}", flush=True)


if __name__ == "__main__":
    main()
