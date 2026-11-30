#!/usr/bin/env python3
"""Find exact orbit-averaged Hamiltonian path certificates."""

import argparse
from fractions import Fraction
import json
from math import lcm
from random import Random

import pynauty
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

from check_census import arguments, census, counts_for_path, edge, edge_orbits, neighbors, verify


def random_path(adj, priorities, orbit_of, rng, budget):
    n = len(adj)
    path = [0]
    remaining = budget

    def visit(u, unseen):
        nonlocal remaining
        if not unseen:
            return True
        remaining -= 1
        if remaining < 0:
            return False
        choices = [v for v in adj[u] if unseen >> v & 1]
        choices.sort(key=lambda v: rng.random() + priorities[orbit_of[edge(u, v)]],
                     reverse=True)
        for v in choices:
            path.append(v)
            if visit(v, unseen ^ (1 << v)):
                return True
            path.pop()
            if remaining < 0:
                break
        return False

    return path if visit(0, (1 << n) - 2) else None


def exact_weights(support, target):
    matrix = [[Fraction(x) for x in column] + [b] for column, b
              in zip(zip(*support), target)]
    width = len(support)
    for j in range(width):
        pivot = next((i for i in range(j, len(matrix)) if matrix[i][j]), None)
        if pivot is None:
            return None
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        divisor = matrix[j][j]
        matrix[j] = [x / divisor for x in matrix[j]]
        for i, row in enumerate(matrix):
            if i != j and (multiplier := row[j]):
                matrix[i] = [x - multiplier * y for x, y in zip(row, matrix[j])]
    if any(row[-1] for row in matrix[width:]):
        return None
    weights = [row[-1] for row in matrix[:width]]
    if not all(w > 0 for w in weights):
        return None
    denominator = lcm(*(w.denominator for w in weights))
    return [int(w * denominator) for w in weights]


def mix(profiles, target):
    vectors = list(profiles)
    result = linprog([0] * len(vectors), A_eq=list(zip(*vectors)),
                     b_eq=[float(t) for t in target], method="highs-ds")
    if not result.success:
        return None
    support = [v for v, w in zip(vectors, result.x) if w > 1e-9]
    if not support:
        return None
    weights = exact_weights(support, target)
    return list(zip(weights, (profiles[v] for v in support))) if weights else None


def optimized_paths(n, edges, orbit_of, group_count):
    edges = sorted(edges) + [(i, n) for i in range(n)]
    rows = [[int(v in e) for e in edges] for v in range(n + 1)]
    lower = [2] * (n + 1)
    upper = lower.copy()
    caps = [0] * len(edges)
    caps[edges.index((0, n))] = 1
    bounds = Bounds(caps, [1] * len(edges))
    cuts = set()
    for i in range(group_count):
        for sign in (-1, 1):
            cost = [sign * int(orbit_of.get(e) == i) for e in edges]
            for _ in range(32):
                result = milp(cost, integrality=[1] * len(edges), bounds=bounds,
                              constraints=LinearConstraint(rows, lower, upper),
                              options={"time_limit": 5})
                if result.x is None:
                    break
                adj = neighbors(n + 1, {e for e, x in zip(edges, result.x) if x > 0.5})
                if any(len(row) != 2 for row in adj):
                    break
                unseen = set(range(n + 1))
                added_cut = False
                while unseen:
                    start = min(unseen)
                    block = [start]
                    unseen.remove(start)
                    for u in block:
                        for v in adj[u]:
                            if v in unseen:
                                block.append(v)
                                unseen.remove(v)
                    if len(block) == n + 1:
                        path = [0]
                        before = n
                        while (after := next(v for v in adj[path[-1]] if v != before)) != n:
                            before = path[-1]
                            path.append(after)
                        yield path
                        break
                    members = set(block)
                    cut = tuple(int((u in members) != (v in members)) for u, v in edges)
                    if cut not in cuts:
                        cuts.add(cut)
                        rows.append(cut)
                        lower.append(2)
                        upper.append(float("inf"))
                        added_cut = True
                if not added_cut:
                    break


def certificate(key, n, edges):
    adj = neighbors(n, edges)
    graph = pynauty.Graph(n, adjacency_dict=dict(enumerate(adj)))
    generators = pynauty.autgrp(graph)[0]
    groups = edge_orbits(n, edges, generators)
    orbit_of = {e: i for i, group in enumerate(groups) for e in group}
    target = tuple(Fraction((n - 1) * len(group), len(edges)) for group in groups)
    profiles = {}
    rng = Random(key)
    group_count = len(groups)

    def candidates():
        for attempt in range(60):
            bias = [0.0] * group_count
            choice = (attempt // 3) % group_count
            if attempt % 3 != 0:
                bias[choice] = 0.7 if attempt % 3 == 1 else -0.7
            path = random_path(adj, bias, orbit_of, rng, 8_000)
            if path is not None:
                yield path
        yield from optimized_paths(n, edges, orbit_of, group_count)

    for path in candidates():
        profile = tuple(counts_for_path(n, orbit_of, group_count, path))
        if profile == target:
            return {"id": key, "generators": generators, "paths": [(1, path)]}
        if profile in profiles:
            continue
        profiles[profile] = path
        if len(profiles) < 2 or any(
            not min(v[i] for v in profiles) <= t <= max(v[i] for v in profiles)
            for i, t in enumerate(target)
        ):
            continue
        family = mix(profiles, target)
        if family:
            return {"id": key, "generators": generators, "paths": family}
    return None


def main():
    args = arguments(argparse.ArgumentParser(description=__doc__))
    inputs = list(census(args.data_dir, args.cubic_max, args.general_max))
    unresolved = []
    with args.certificates.open("w") as out:
        for key, n, edges in inputs:
            record = certificate(key, n, edges)
            if record is None:
                unresolved.append(key)
                print(f"unresolved: {key}, order {n}", flush=True)
                continue
            verify(n, edges, record)
            print(json.dumps(record, separators=(",", ":")), file=out, flush=True)
    print(f"{len(inputs) - len(unresolved)}/{len(inputs)} exact certificates")
    if unresolved:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
