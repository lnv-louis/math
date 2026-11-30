#!/usr/bin/env python3
"""Maximize a 3-sunflower-free union of orbits on uniform sets."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, gcd, isqrt

from ortools.sat.python import cp_model

from search_spread import mask, points, projective_seed


def field_operations(order):
    binary_polynomials = {4: 0b111, 8: 0b1011, 16: 0b10011, 32: 0b100101}
    if order in binary_polynomials:
        polynomial = binary_polynomials[order]

        def multiply(a, b):
            result = 0
            while b:
                if b & 1:
                    result ^= a
                b >>= 1
                a <<= 1
                if a & order:
                    a ^= polynomial
            return result

        return int.__xor__, multiply, tuple(1 << i for i in range(order.bit_length() - 1))
    if order < 2 or any(order % d == 0 for d in range(2, isqrt(order) + 1)):
        raise ValueError("expected a prime field order or 4, 8, 16, 32")
    return (lambda a, b: (a + b) % order), (lambda a, b: a * b % order), (1,)


def generators(group, degree):
    def cycle(start, step, length):
        p = list(range(degree))
        xs = range(start, start + step * length, step)
        for i, x in enumerate(xs):
            p[x] = xs[(i + 1) % length]
        return tuple(p)

    if group == "cyclic":
        return [cycle(0, 1, degree)]
    if group.startswith("product-"):
        a = int(group.removeprefix("product-"))
        if a < 2 or degree % a or gcd(a, degree // a) == 1:
            raise ValueError("product-a needs noncyclic Z_a × Z_(degree/a)")
        b = degree // a
        return [
            tuple((x // b + 1) % a * b + x % b for x in range(degree)),
            tuple(x // b * b + (x + 1) % b for x in range(degree)),
        ]
    if group in {"projective", "projective-wreath",
                 "projective-c5-product", "projective-c5-wreath"}:
        if degree % 6:
            raise ValueError("projective needs a multiple of six moved points")
        if group == "projective-c5-product":
            return [cycle(x, 1, 5) for x in range(0, degree, 6)]
        block_perms = [
            tuple((x + 6) % degree for x in range(degree)),
            tuple((x + 6) % 12 if degree >= 12 and x < 12 else x for x in range(degree)),
        ]
        if group == "projective-c5-wreath":
            return [cycle(0, 1, 5), *block_perms]
        seed = set(projective_seed())
        perms = [p for p in permutations(range(6))
                 if all(mask(p[x] for x in points(edge)) in seed for edge in seed)]
        if group == "projective":
            return [tuple(x // 6 * 6 + p[x % 6] for x in range(degree)) for p in perms]
        return [(*p, *range(6, degree)) for p in perms] + block_perms
    if group == "ahs":
        if degree != 9:
            raise ValueError("ahs acts on nine moved points")
        return [
            cycle(0, 1, 3), cycle(0, 1, 2),
            tuple((x + 3) % 9 for x in range(9)),
            tuple((x + 3) % 6 if x < 6 else x for x in range(9)),
        ]
    if group not in {"agl", "psl"}:
        raise ValueError(f"unknown group {group}")
    q = degree - (group == "psl")
    add, multiply, basis = field_operations(q)
    translations = [tuple(add(x, t) for x in range(q)) for t in basis]
    if group == "psl":
        minus_one = next(x for x in range(1, q) if add(x, 1) == 0)
        inversion = tuple(next(y for y in range(1, q) if multiply(x, y) == minus_one)
                          for x in range(1, q))
        return [(*p, q) for p in translations] + [(q, *inversion, 0)]
    return translations + [tuple(multiply(a, x) for x in range(q)) for a in range(2, q)]


def uniform_orbits(width, ground, group, fixed):
    degree = ground - fixed
    images = [tuple(1 << x for x in (*p, *range(degree, ground)))
              for p in generators(group, degree)]
    unseen = {mask(c) for c in combinations(range(ground), width)}
    orbits = []
    for edge in sorted(unseen):
        if edge not in unseen:
            continue
        unseen.remove(edge)
        orbit = [edge]
        for edge in orbit:
            xs = points(edge)
            for p in images:
                other = sum(p[x] for x in xs)
                if other in unseen:
                    unseen.remove(other)
                    orbit.append(other)
        orbits.append(tuple(sorted(orbit)))
    return orbits


def self_conflict(orbit, intersecting):
    a, *others = orbit
    if intersecting and any(not a & b for b in others):
        return True
    links = {}
    for b in others:
        core = a & b
        petals = links.setdefault(core, [])
        petal = b ^ core
        if any(not petal & c for c in petals):
            return True
        petals.append(petal)
    return False


def conflicts(orbits, width, ground, intersecting):
    full = (1 << ground) - 1
    owner = {edge: i for i, orbit in enumerate(orbits) for edge in orbit}
    pairs = [set() for _ in orbits]

    @lru_cache(maxsize=4096)
    def petals(available, size):
        return tuple(map(mask, combinations(points(available), size)))

    def thirds(a, b):
        core = a & b
        size = width - core.bit_count()
        available = full ^ (a | b)
        if size <= available.bit_count():
            for c in petals(available, size):
                j = owner.get(core | c)
                if j is not None:
                    yield j

    for i, (a, *others) in enumerate(orbits):
        for b in others:
            for j in thirds(a, b):
                pairs[i].add(j)
                pairs[j].add(i)
        if intersecting:
            for j in range(i + 1, len(orbits)):
                if any(not a & b for b in orbits[j]):
                    pairs[i].add(j)
                    pairs[j].add(i)
    for i, (a, *_) in enumerate(orbits):
        for j in sorted(pairs[i]):
            if i < j:
                yield (i, j)
        for j in range(i + 1, len(orbits)):
            if j in pairs[i]:
                continue
            ks = set()
            for b in orbits[j]:
                for k in thirds(a, b):
                    if k > j and k not in pairs[i] and k not in pairs[j]:
                        ks.add(k)
            for k in sorted(ks):
                yield (i, j, k)


def verify(family, width, ground, intersecting):
    sets = tuple(frozenset(points(edge)) for edge in family)
    universe = set(range(ground))
    if len(set(sets)) != len(sets) or any(
        len(edge) != width or not edge <= universe for edge in sets
    ):
        raise ValueError("invalid uniform family")
    if intersecting and any(not a & b for a, b in combinations(sets, 2)):
        raise ValueError("disjoint pair")
    if any(a & b == a & c == b & c for a, b, c in combinations(sets, 3)):
        raise ValueError("sunflower triple")


def solve(orbits, width, ground, intersecting, seconds):
    model = cp_model.CpModel()
    xs = [model.new_bool_var(f"orbit_{i}") for i in range(len(orbits))]
    count = 0
    for bad in conflicts(orbits, width, ground, intersecting):
        model.add_bool_or([~xs[i] for i in bad])
        count += 1
    for codim, limit in [(1, 2), (2, 6), (3, 20), (4, 83)]:
        rank = width - codim
        if rank < 0 or sum(map(len, orbits)) <= limit:
            continue
        links = {}
        for i, orbit in enumerate(orbits):
            for edge in orbit:
                for core in combinations(points(edge), rank):
                    links.setdefault(core, Counter())[i] += 1
        seen = set()
        for counts in links.values():
            row = tuple(counts.items())
            if counts.total() > limit and row not in seen:
                seen.add(row)
                model.add(sum(n * xs[i] for i, n in row) <= limit)
    model.maximize(sum(len(orbit) * var for orbit, var in zip(orbits, xs)))
    print(f"  surviving={len(orbits)} conflicts={count}", flush=True)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = seconds
    status = solver.solve(model)
    if status == cp_model.UNKNOWN:
        return (), sum(map(len, orbits)), solver.status_name(status)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise RuntimeError(solver.status_name(status))
    witness = tuple(edge for orbit, x in zip(orbits, xs) if solver.value(x) for edge in orbit)
    verify(witness, width, ground, intersecting)
    return witness, int(solver.best_objective_bound), solver.status_name(status)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("ground", type=int)
    parser.add_argument("group", help="cyclic, product-a, agl, psl, projective, "
                        "projective-wreath, projective-c5-product, projective-c5-wreath, ahs")
    parser.add_argument("--fixed", type=int, default=0)
    parser.add_argument("--mode", choices=["both", "all", "intersecting"], default="both")
    parser.add_argument("--seconds", type=float, default=30)
    args = parser.parse_args()
    k, v = args.width, args.ground
    if not (2 <= k <= v and 0 <= args.fixed < v and args.seconds > 0):
        parser.error("require 2 <= width <= ground, 0 <= fixed < ground, and seconds > 0")
    try:
        orbits = uniform_orbits(k, v, args.group, args.fixed)
    except ValueError as exc:
        parser.error(str(exc))
    assert sum(map(len, orbits)) == comb(v, k)
    for intersecting in (False, True):
        mode = "intersecting" if intersecting else "all"
        if args.mode not in ("both", mode):
            continue
        print(f"k={k} v={v} group={args.group} fixed={args.fixed} mode={mode} "
              f"orbits={len(orbits)}", flush=True)
        allowed = [o for o in orbits if not self_conflict(o, intersecting)]
        witness, bound, status = solve(allowed, k, v, intersecting, args.seconds)
        target = isqrt(10 ** (k - intersecting)) + 1
        print(f"  verified={len(witness)} upper={bound} target={target} status={status}",
              flush=True)
        print(f"  witness={tuple(map(points, witness))}", flush=True)


if __name__ == "__main__":
    main()
