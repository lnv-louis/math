#!/usr/bin/env python3
"""CP-SAT neighbourhood search for uniform three-sunflower-free families."""

import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from random import Random

from ortools.sat.python import cp_model

from search_spread import abbott_hanson_seed, double, mask, points, projective_seed, substitute


def verify(family, width, ground, intersecting):
    family = tuple(family)
    if len(set(family)) != len(family) or any(
        not 0 < edge < 1 << ground or edge.bit_count() != width for edge in family
    ):
        raise ValueError("invalid uniform family")
    if intersecting and any(not (a & b) for a, b in combinations(family, 2)):
        raise ValueError("disjoint pair")
    if any(a & b == a & c == b & c for a, b, c in combinations(family, 3)):
        raise ValueError("sunflower triple")


def seeds():
    ahs = abbott_hanson_seed()
    triples = projective_seed()
    two_points = mask((9, 10))
    axante = tuple(edge | (1 << y) for edge in ahs for y in (9, 10)) + tuple(
        two_points | (edge << 11) for edge in double(triples)
    )
    cyclic_reps = (
        (0, 2, 3, 5, 9), (0, 2, 5, 6, 9), (0, 3, 5, 8, 9),
        (0, 5, 6, 8, 9), (0, 1, 3, 7, 10),
    )
    cyclic = tuple(mask((x + t) % 15 for x in rep) for rep in cyclic_reps for t in range(15))
    triangle = tuple(map(mask, combinations(range(3), 2)))
    width5_product = tuple(a | (b << 12) for a, b in product(double(triples), double(triangle)))
    width6 = substitute(triangle, triples)
    return {
        "axante": axante,
        "cyclic": cyclic,
        "product": width5_product,
        "triangle": width6,
        "double-triangle": double(width6),
    }


def member_index(width, ground):
    """Index the whole ground-set slice for batch checks against fixed members."""
    edges = tuple(map(mask, combinations(range(ground), width)))
    nbytes = (len(edges) + 7) // 8
    by_point = [bytearray(nbytes) for _ in range(ground)]
    for i, edge in enumerate(edges):
        for p in points(edge):
            by_point[p][i // 8] |= 1 << (i % 8)
    by_point = tuple(int.from_bytes(col, "little") for col in by_point)
    all_edges = (1 << len(edges)) - 1

    @lru_cache(maxsize=max(1, 6_000_000 // nbytes))
    def contains(core):
        found = all_edges
        for p in points(core):
            found &= by_point[p]
        return found

    def compatible(fixed, intersecting):
        allowed = all_edges
        for a in fixed:
            allowed &= ~contains(a)
            if intersecting:
                meets = 0
                for p in points(a):
                    meets |= by_point[p]
                allowed &= meets
        for a, b in combinations(fixed, 2):
            # A third member contains the core and avoids both petals.
            bad = allowed & contains(a & b)
            if bad:
                for p in points(a ^ b):
                    bad &= ~by_point[p]
                    if not bad:
                        break
                allowed ^= bad
                if not allowed:
                    break
        return [
            edges[8 * i + j] for i, byte in enumerate(allowed.to_bytes(nbytes, "little"))
            if byte for j in range(8) if byte & (1 << j)
        ]

    return compatible


def petal_conflicts(anchor, indexed):
    traces = defaultdict(list)
    for i, edge in indexed:
        core = edge & anchor
        for j, earlier in traces[core]:
            if earlier & edge == core:
                yield j, i
        traces[core].append((i, edge))


def optimize(fixed, pool, hint, intersecting, budget):
    """Optimize a pool already screened against zero or more fixed members."""
    if not pool:
        return fixed, "OPTIMAL"
    model = cp_model.CpModel()
    variables = [model.new_bool_var(f"edge_{i}") for i in range(len(pool))]
    indexed = list(enumerate(pool))
    bad_pairs = set()
    if intersecting:
        bad_pairs.update((i, j) for (i, a), (j, b) in combinations(indexed, 2) if not a & b)
    for anchor in fixed:
        bad_pairs.update(petal_conflicts(anchor, indexed))
    for i, j in sorted(bad_pairs):
        model.add_bool_or([~variables[i], ~variables[j]])
    for i, a in indexed:
        for j, k in petal_conflicts(a, indexed[i + 1:]):
            if (i, j) not in bad_pairs and (i, k) not in bad_pairs and (j, k) not in bad_pairs:
                model.add_bool_or([~variables[i], ~variables[j], ~variables[k]])
    model.maximize(sum(variables))
    for edge, var in zip(pool, variables):
        model.add_hint(var, int(edge in hint))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_deterministic_time = budget
    status = solver.solve(model)
    if status == cp_model.UNKNOWN:
        return fixed + tuple(edge for edge in pool if edge in hint), "UNKNOWN"
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise RuntimeError(solver.status_name(status))
    return fixed + tuple(edge for edge, var in zip(pool, variables) if solver.value(var)), (
        solver.status_name(status)
    )


def improve(seed, width, ground, intersecting, rounds, pool_size, budget, random_seed):
    verify(seed, width, ground, intersecting)
    compatible = member_index(width, ground)
    rng = Random(random_seed)
    best = current = tuple(sorted(seed))
    for step in range(rounds):
        if step % 2:
            free = mask(rng.sample(range(ground), rng.randint(1, min(3, ground))))
            removed = {edge for edge in current if edge & free}
        else:
            fraction = rng.choice((0.08, 0.16, 0.28, 0.4))
            removed = set(rng.sample(current, max(1, int(len(current) * fraction)))) if current else set()
        fixed = tuple(edge for edge in current if edge not in removed)
        candidates = [edge for edge in compatible(fixed, intersecting) if edge not in removed]
        n = min(len(candidates), max(0, pool_size - len(removed)))
        pool = sorted(removed.union(rng.sample(candidates, n)))
        trial, status = optimize(fixed, pool, removed, intersecting, budget)
        if len(trial) >= len(current):
            current = tuple(sorted(trial))
        if len(trial) > len(best):
            best = current
        print(f"round={step + 1} fixed={len(fixed)} eligible={len(candidates) + len(removed)} "
              f"pool={len(pool)} trial={len(trial)} best={len(best)} {status}", flush=True)
    verify(best, width, ground, intersecting)
    return best


def main():
    available = seeds()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("ground", type=int)
    parser.add_argument("seed", choices=available)
    parser.add_argument("--mode", choices=("all", "intersecting"), required=True)
    parser.add_argument("--rounds", type=int, default=100)
    parser.add_argument("--pool", type=int, default=160)
    parser.add_argument("--budget", type=float, default=0.1, help="CP-SAT deterministic time per round")
    parser.add_argument("--random-seed", type=int, default=0)
    parser.add_argument("--witness", action="store_true")
    args = parser.parse_args()
    if not (2 <= args.width <= args.ground and args.rounds >= 0 and args.pool > 0 and args.budget > 0):
        parser.error("require 2 <= width <= ground, nonnegative rounds, and positive pool and budget")
    seed = available[args.seed]
    intersecting = args.mode == "intersecting"
    try:
        verify(seed, args.width, args.ground, intersecting)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"k={args.width} v={args.ground} mode={args.mode} seed={args.seed} size={len(seed)}", flush=True)
    best = improve(seed, args.width, args.ground, intersecting, args.rounds, args.pool,
                   args.budget, args.random_seed)
    print(f"checked best={len(best)}", flush=True)
    if args.witness:
        print(tuple(map(points, best)))


if __name__ == "__main__":
    main()
