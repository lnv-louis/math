#!/usr/bin/env python3
"""Search for intersecting uniform 3-sunflower-free families."""

import argparse
from collections import defaultdict
from itertools import combinations, product
from random import Random

from search_spread import abbott_hanson_seed, mask, points, projective_seed, sunflower


def verify(family, width, ground=None):
    sets = tuple(frozenset(points(edge)) for edge in family)
    if len(set(sets)) != len(sets) or any(len(edge) != width for edge in sets):
        raise ValueError("family is not uniform with distinct members")
    if ground is not None and any(max(edge) >= ground for edge in sets):
        raise ValueError("edge outside the ground set")
    for a, b in combinations(sets, 2):
        if not a & b:
            raise ValueError("disjoint pair")
    for a, b, c in combinations(sets, 3):
        if not (a & b | a & c | b & c) - (a & b & c):
            raise ValueError("sunflower triple")


def exact_triples():
    """Maximize over all ground sets, identifying unused outside vertices."""
    base = (mask((0, 1, 2)), mask((0, 3, 4)))
    # If all pairs meet twice, the members lie in a 4-set or share a pair.
    # Otherwise fix these two members. Every other member meets their union
    # at least twice: missing 0 requires two hits, and containing only 0
    # from the union would make a sunflower with the fixed two members.
    internal = [
        edge for triple in combinations(range(5), 3)
        if (edge := mask(triple)) not in base and all(edge & a for a in base)
    ]
    types = [
        edge for pair in combinations(range(5), 2)
        if all((edge := mask(pair)) & a for a in base)
    ]
    family = list(base)
    best = base
    nodes = 0

    def can_add(edge):
        return all(edge & a for a in family) and not any(
            sunflower(edge, a, b) for a, b in combinations(family, 2)
        )

    def visit_type(i, fresh):
        nonlocal best, nodes
        nodes += 1
        if len(family) > len(best):
            best = tuple(family)
        # Three sets on one fixed pair would be a sunflower.
        if i == len(types) or len(family) + 2 * (len(types) - i) <= len(best):
            return
        visit_type(i + 1, fresh)
        for x in range(5, fresh + 1):
            first = types[i] | 1 << x
            if not can_add(first):
                continue
            family.append(first)
            after_first = max(fresh, x + 1)
            visit_type(i + 1, after_first)
            for y in range(x + 1, after_first + 1):
                second = types[i] | 1 << y
                if can_add(second):
                    family.append(second)
                    visit_type(i + 1, max(after_first, y + 1))
                    family.pop()
            family.pop()

    def visit_internal(i):
        if i == len(internal):
            visit_type(0, 5)
            return
        edge = internal[i]
        if can_add(edge):
            family.append(edge)
            visit_internal(i + 1)
            family.pop()
        visit_internal(i + 1)

    visit_internal(0)
    verify(best, 3)
    print(f"k=3 unrestricted ground: exact {len(best)} ({nodes} nodes)", flush=True)
    print("  witness:", tuple(map(points, best)), flush=True)


def greedy(edges, initial, rng, rounds):
    best = tuple(initial)
    family = best
    ordered = list(edges)
    for iteration in range(rounds):
        if iteration % 25 == 0:
            keep = family[:1]
        else:
            keep = family[:1] + tuple(rng.sample(
                family[1:], max(0, len(family) - rng.randrange(2, 10))
            ))
        rng.shuffle(ordered)
        family = list(keep)
        blocked = set(keep)
        for edge in ordered:
            if edge not in blocked and all(edge & a for a in family) and not any(
                sunflower(edge, a, b) for a, b in combinations(family, 2)
            ):
                blocked.add(edge)
                family.append(edge)
        family = tuple(family)
        if len(family) > len(best):
            best = family
    return best


def sunflower_constraints(edges, width, ground, eager, solver, top_id):
    from pysat.card import CardEnc

    buckets = defaultdict(list)
    ranks = [width - 1, width - 2]
    if eager:
        ranks.extend(rank for rank in range(1, width - 2)
                     if 3 * width - 2 * rank <= ground)
    for i, edge in enumerate(edges, 1):
        members = points(edge)
        for rank in ranks:
            for subset in combinations(members, rank):
                core = mask(subset)
                buckets[core].append((i, edge ^ core))
    for bucket in buckets.values():
        petal_size = bucket[0][1].bit_count()
        if petal_size == 1:
            for triple in combinations(bucket, 3):
                solver.add_clause([-i for i, _ in triple])
        else:
            # Links of rank two are graphs of maximum degree two without
            # a three-edge matching; paths and cycles give at most six edges.
            if petal_size == 2 and len(bucket) > 6:
                card = CardEnc.atmost([i for i, _ in bucket], bound=6, top_id=top_id)
                solver.append_formula(card.clauses)
                top_id = card.nv
            for bi, (i, a) in enumerate(bucket):
                for bj in range(bi + 1, len(bucket)):
                    j, b = bucket[bj]
                    if not a & b:
                        for bk in range(bj + 1, len(bucket)):
                            k, c = bucket[bk]
                            if not (a | b) & c:
                                solver.add_clause([-i, -j, -k])
    return top_id


def canonical_labels(edges, ground, anchors, solver, top_id):
    # Maximize the family characteristic vector lexicographically among
    # relabelings preserving each anchor. Compare it with every adjacent
    # transposition within each block of equivalent points.
    variables = {edge: i for i, edge in enumerate(edges, 1)}
    groups = defaultdict(list)
    for x in range(ground):
        groups[tuple(a >> x & 1 for a in anchors)].append(x)
    for group in groups.values():
        for x, y in zip(group, group[1:]):
            bits = 1 << x | 1 << y
            prefix = None
            for i, edge in enumerate(edges, 1):
                if edge & bits != 1 << x:
                    continue
                j = variables[edge ^ bits]
                guard = [] if prefix is None else [-prefix]
                solver.add_clause([*guard, i, -j])
                top_id += 1
                solver.add_clause([*guard, i, j, top_id])
                solver.add_clause([*guard, -i, -j, top_id])
                prefix = top_id
    return top_id


def solve(width, ground, target, budget, rounds, only_target, eager):
    from pysat.card import CardEnc
    from pysat.solvers import Cadical195

    first = (1 << width) - 1
    edges = tuple(mask(c) for c in combinations(range(ground), width) if mask(c) & first)
    if len(edges) < target:
        print(f"k={width} v={ground}: UNSAT at {target} (only {len(edges)} candidates)")
        return
    initial = (first,)
    if width == 4 and ground >= 9:
        seed = abbott_hanson_seed()
        order = points(seed[0]) + tuple(x for x in range(9) if not seed[0] & 1 << x)
        rename = {x: i for i, x in enumerate(order)}
        initial = tuple(mask(rename[x] for x in points(edge)) for edge in seed)
    elif width == 5 and ground >= 12:
        pairs = [mask(pair) for start in (0, 3)
                 for pair in combinations(range(start, start + 3), 2)]
        initial = tuple(triple | pair << 6
                        for triple, pair in product(projective_seed(), pairs))
    elif width == 5 and ground >= 10:
        initial = tuple(mask((0, *(x + 1 for x in points(edge))))
                        for edge in abbott_hanson_seed())
    elif width == 4 and ground >= 7:
        initial = tuple(mask((0, *(x + 1 for x in points(edge))))
                        for edge in projective_seed())
    if initial[0] != first:
        order = points(initial[0]) + tuple(x for x in range(ground) if not initial[0] & 1 << x)
        rename = {x: i for i, x in enumerate(order)}
        initial = tuple(mask(rename[x] for x in points(edge)) for edge in initial)
    best = greedy(edges, initial, Random(ground), rounds)
    verify(best, width, ground)
    print(f"k={width} v={ground}: verified initial lower bound {len(best)}", flush=True)
    print("  witness:", tuple(map(points, best)), flush=True)
    if len(best) >= target:
        return

    anchors = (first,)
    if width == 4 and len(best) >= 23:
        # A 2-intersecting family is of size at most 23. If two members
        # meet in exactly two points, at most six members contain both
        # common points, and at most one member contains neither. A member
        # containing one must also meet both exclusive pairs, so lies over
        # one of eight such triples, each of codegree at most two. If all
        # pairs meet in three points, all share a triple or lie in a 5-set.
        anchors += (mask((0, 4, 5, 6)),)
        # A member must meet both anchors and not make a sunflower with them.
        edges = tuple(edge for edge in edges if edge & anchors[1]
                      and (edge in anchors or not sunflower(edge, *anchors)))
    with Cadical195() as solver:
        for anchor in anchors:
            solver.add_clause([edges.index(anchor) + 1])
        for i, a in enumerate(edges, 1):
            for j in range(i, len(edges)):
                if not a & edges[j]:
                    solver.add_clause([-i, -(j + 1)])
        top_id = sunflower_constraints(edges, width, ground, eager, solver, len(edges))
        top_id = canonical_labels(edges, ground, anchors, solver, top_id)
        for size in (target,) if only_target else range(target, len(best), -1):
            if size <= len(best):
                break
            selected = list(range(1, len(edges) + 1))
            if size > len(selected):
                print(f"k={width} v={ground}: UNSAT at {size} (too few candidates)", flush=True)
                continue
            card = CardEnc.atleast(selected, bound=size, top_id=top_id)
            gate = max(card.nv, top_id) + 1
            top_id = gate
            solver.append_formula([[-gate, *clause] for clause in card.clauses])
            solver.set_phases([i if edge in best else -i for i, edge in enumerate(edges, 1)])
            for _ in range(budget):
                solver.conf_budget(1000)
                status = solver.solve_limited(assumptions=[gate])
                if status is None:
                    continue
                if status is False:
                    break
                model = set(solver.get_model())
                chosen = tuple(i for i in selected if i in model)
                assert len(chosen) >= size
                invalid = 0
                for i, j, k in combinations(chosen, 3):
                    if sunflower(edges[i - 1], edges[j - 1], edges[k - 1]):
                        solver.add_clause([-i, -j, -k])
                        invalid += 1
                if not invalid:
                    best = tuple(edges[i - 1] for i in chosen)
                    verify(best, width, ground)
                    print(f"k={width} v={ground}: verified SAT model {len(best)}", flush=True)
                    print("  witness:", tuple(map(points, best)), flush=True)
                    break
            else:
                status = None
            solver.add_clause([-gate])
            label = {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[status]
            print(f"k={width} v={ground}: {label} at {size}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=(3, 4, 5))
    parser.add_argument("ground", type=int, nargs="?")
    parser.add_argument("--target", type=int)
    parser.add_argument("--budget", type=int, default=60, help="thousands of conflicts per query")
    parser.add_argument("--rounds", type=int, default=100, help="greedy starting rounds")
    parser.add_argument("--only-target", action="store_true", help="skip lower cardinalities")
    parser.add_argument("--eager", action="store_true", help="encode all sunflower clauses upfront")
    args = parser.parse_args()
    if args.width == 3:
        exact_triples()
    elif (args.ground is None or args.ground < args.width or args.budget < 1
          or args.rounds < 0 or args.target is not None and args.target < 1):
        parser.error("SAT search needs ground >= width, positive budget/target and nonnegative rounds")
    else:
        target = args.target if args.target is not None else {4: 32, 5: 101}[args.width]
        solve(args.width, args.ground, target, args.budget, args.rounds,
              args.only_target, args.eager)


if __name__ == "__main__":
    main()
