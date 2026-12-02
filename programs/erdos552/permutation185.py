"""Screen degree-preserving quotient switches and test permutation lifts."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
from time import monotonic

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from voltage185 import (adjacent, base_edges, canonical, circulants, encode, forest,
                        lift, linear_obstruction, no_four_cycles)


def circulant_bases():
    return [base_edges(37, steps) for _, steps in sorted(
        x for x in circulants() if x[1] == canonical(x[1]))]


def squares(adj):
    for a, b in combinations(range(len(adj)), 2):
        for c, d in combinations(sorted(adj[a] & adj[b]), 2):
            if a < min(c, d):
                yield a, c, b, d


def square_rank(n, edges):
    adj = adjacent(n, edges)
    bits = {e: 1 << i for i, e in enumerate(sorted(edges - set(forest(adj))))}
    pivots = {}
    for cycle in squares(adj):
        row = sum(bits.get(tuple(sorted(e)), 0) for e in zip(cycle, cycle[1:] + cycle[:1]))
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots), len(bits)


def odd_affine_slopes(n, edges):
    adj = adjacent(n, edges)
    bits = {e: 2 << i for i, e in enumerate(sorted(edges - set(forest(adj))))}
    pivots = {}
    for cycle in squares(adj):
        oriented = list(zip(cycle, cycle[1:] + cycle[:1]))
        row = sum(bits.get(tuple(sorted(e)), 0) for e in oriented)
        row |= (sum(1 if u < v else -1 for u, v in oriented) // 2) % 2
        while row > 1:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
        if row == 1:
            return False
    return True


def permutation_cnf(n, edges, size):
    adj = adjacent(n, edges)
    pool = IDPool()
    cnf = []

    def matrix():
        rows = [[pool.id() for _ in range(size)] for _ in range(size)]
        for line in (*rows, *zip(*rows)):
            cnf.extend(CardEnc.equals(list(line), 1, vpool=pool).clauses)
        return rows

    choices = {e: matrix() for e in sorted(edges)}

    def orient(u, v):
        return choices[u, v] if u < v else list(zip(*choices[v, u]))

    for u, v in forest(adj):
        cnf.extend([row[i]] for i, row in enumerate(choices[u, v]))
    indices = range(size)
    for a, b in combinations(range(n), 2):
        middle = sorted(adj[a] & adj[b])
        if len(middle) > size:
            return [[]], choices
        if len(middle) < 2:
            continue
        paths = []
        for c in middle:
            left, right = orient(a, c), orient(c, b)
            path = matrix()
            paths.append(path)
            cnf.extend([-left[i][j], -right[j][k], path[i][k]]
                       for i, j, k in product(indices, repeat=3))
        for lhs, rhs in combinations(paths, 2):
            cnf.extend([-lhs[i][j], -rhs[i][j]] for i, j in product(indices, repeat=2))
    return cnf, choices


def permutation_lift(labels, size):
    return {(u*size+i, v*size+j) for (u, v), label in labels.items() for i, j in enumerate(label)}


def reflected_kernel(n, edges, max_nullity=6):
    adj = adjacent(n, edges)
    variables = sorted(edges - set(forest(adj)))
    index = {e: i for i, e in enumerate(variables)}
    pivots = {}
    tests = []

    def add(row, other, scale):
        for i, coeff in other.items():
            if value := (row.get(i, 0) + coeff*scale) % 5:
                row[i] = value
            else:
                row.pop(i, None)

    for a, b in combinations(range(n), 2):
        paths = []
        for c in sorted(adj[a] & adj[b]):
            paths.append({index[e]: coeff for x, y, coeff in ((a, c, -1), (c, b, 1))
                          if (e := tuple(sorted((x, y)))) in index})
        if len(paths) > 5:
            return None, False, None
        if len(paths) > 1:
            tests.append(paths)
        if len(paths) != 5:
            continue
        row = {}
        for path in paths:
            add(row, path, 1)
        for i in sorted(pivots):
            if i in row:
                add(row, pivots[i], -row[i])
        if row:
            i = min(row)
            pivots[i] = {j: value*pow(row[i], -1, 5) % 5 for j, value in row.items()}

    free = sorted(set(range(len(variables))) - pivots.keys())
    if len(free) > max_nullity:
        return len(free), None, None
    rows = [(i, [(j, k) for j, k in pivots[i].items() if i != j]) for i in sorted(pivots, reverse=True)]
    tests = [[list(path.items()) for path in paths] for paths in tests]
    vector = [0] * len(variables)
    for assignment in product(range(5), repeat=len(free)):
        for i, value in zip(free, assignment):
            vector[i] = value
        for i, terms in rows:
            vector[i] = -sum(vector[j]*coeff for j, coeff in terms) % 5
        if all(len({sum(vector[j]*coeff for j, coeff in path) % 5 for path in paths}) == len(paths)
               for paths in tests):
            return len(free), True, {e: vector[index[e]] if e in index else 0 for e in edges}
    return len(free), False, None


def switched(edges, rng):
    for _ in range(384):
        (a, b), (c, d) = rng.sample(sorted(edges), 2)
        if len({a, b, c, d}) < 4:
            continue
        if rng.randrange(2):
            c, d = d, c
        added = {tuple(sorted(e)) for e in ((a, c), (b, d))}
        if added & edges:
            continue
        removed = {tuple(sorted(e)) for e in ((a, b), (c, d))}
        candidate = (edges - removed) | added
        adj = adjacent(37, candidate)
        if all(len(x & y) <= 5 for x, y in combinations(adj, 2)):
            return candidate
    return None


def screen(bases):
    rng = Random(552185)
    seen = set()
    cases = []
    for start in bases:
        edges = start
        for _ in range(40):
            candidate = switched(edges, rng)
            if candidate is None:
                break
            edges = candidate
            signature = frozenset(edges)
            if signature in seen:
                continue
            seen.add(signature)
            adj = adjacent(37, edges)
            assert all(len(row) == 12 for row in adj)
            triangles = {sum(len(adj[v] & adj[w]) for w in adj[v]) // 2 for v in range(37)}
            if len(triangles) < 2:
                continue
            rank, collision = linear_obstruction(37, edges)
            cases.append((collision is not None, rank, sum(1 for _ in squares(adj)), signature))
    return sorted(cases, key=lambda case: (*case[:3], sorted(case[3])))


def verify():
    checks = 0
    reflected_checks = 0
    for n, edges in [(4, base_edges(4, [1])), (4, base_edges(4, [1, 2])),
                     (5, base_edges(5, [1, 2]))]:
        for size in (2, 3):
            clauses, choices = permutation_cnf(n, edges, size)
            identity = tuple(range(size))
            tree = set(forest(adjacent(n, edges)))
            options = [(identity,) if edge in tree else list(permutations(identity)) for edge in choices]
            expected = any(no_four_cycles(n*size, permutation_lift(dict(zip(choices, labels)), size))
                           for labels in product(*options))
            with Solver(name="cadical195", bootstrap_with=clauses) as solver:
                assert solver.solve() == expected
            checks += 1
            clauses, choices = encode(n, edges, size, reflected=True)
            options = [(0,) if edge in tree else range(size) for edge in choices]
            expected = any(no_four_cycles(n*size, lift(dict(zip(choices, labels)), size, reflected=True))
                           for labels in product(*options))
            with Solver(name="cadical195", bootstrap_with=clauses) as solver:
                assert solver.solve() == expected
            reflected_checks += 1
    assert square_rank(4, base_edges(4, [1])) == (1, 1)
    assert square_rank(3, base_edges(3, [1])) == (0, 1)
    for edges in (base_edges(4, [1]), base_edges(4, [1, 2])):
        cycles = list(squares(adjacent(4, edges)))
        expected = any(all(sum((1 if u < v else -1)*label[tuple(sorted((u, v)))]
                          for u, v in zip(cycle, cycle[1:] + cycle[:1])) % 4 == 0 for cycle in cycles)
                       for label in (dict(zip(sorted(edges), values))
                                     for values in product((1, 3), repeat=len(edges))))
        assert odd_affine_slopes(4, edges) == expected
    for n, edges in [(4, base_edges(4, [1])), (5, base_edges(5, [1, 2]))]:
        _, feasible, voltages = reflected_kernel(n, edges)
        clauses, _ = encode(n, edges, 5, reflected=True)
        with Solver(name="cadical195", bootstrap_with=clauses) as solver:
            assert solver.solve() == feasible
        assert voltages is None or no_four_cycles(5*n, lift(voltages, 5, reflected=True))
    print(f"{checks} permutation-lift SAT decisions agree with exhaustive lifts.")
    print(f"{reflected_checks} reflected-lift SAT decisions agree with exhaustive lifts.")
    print("Two small reflected-kernel enumerations agree with the SAT encoding.")


def solve(edges, permutation, reflected, seconds, budget, output):
    clauses, choices = (permutation_cnf(37, edges, 5) if permutation
                        else encode(37, edges, 5, reflected=reflected))
    start = monotonic()
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        status = solver.solve() if seconds is None else None
        while seconds is not None and monotonic()-start < seconds:
            remaining = budget - solver.accum_stats()["conflicts"]
            if remaining <= 0:
                break
            solver.conf_budget(min(remaining, 3000))
            status = solver.solve_limited()
            if status is not None:
                break
        print(f"Result: {status}; conflicts {solver.accum_stats()['conflicts']}; {monotonic()-start:.2f}s",
              flush=True)
        if status:
            model = set(solver.get_model())
            if permutation:
                witness = permutation_lift({e: tuple(next(j for j, lit in enumerate(row) if lit in model)
                                                     for row in rows) for e, rows in choices.items()}, 5)
            else:
                witness = lift({e: next(i for i, lit in enumerate(row) if lit in model)
                                for e, row in choices.items()}, 5, reflected=reflected)
            assert no_four_cycles(185, witness) and all(len(row) == 12 for row in adjacent(185, witness))
            output.write_text("".join(f"{u} {v}\n" for u, v in sorted(witness)))
            print(f"Verified a 12-regular C4-free lift: {output}", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--affine", action="store_true")
    parser.add_argument("--reflected-kernel", action="store_true")
    parser.add_argument("--generate", type=Path)
    parser.add_argument("--base", type=Path)
    parser.add_argument("--circulant", type=int)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--permutation", action="store_true")
    group.add_argument("--reflected", action="store_true")
    parser.add_argument("--until-decision", action="store_true")
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--budget", type=int, default=1000000)
    parser.add_argument("--output", type=Path, default=Path("lift185.edges"))
    args = parser.parse_args()
    if args.verify:
        verify()
    elif args.affine:
        for i, edges in enumerate(circulant_bases()):
            print(f"Circulant case {i}: square-space rank {square_rank(37, edges)}; "
                  f"odd affine logarithms feasible: {odd_affine_slopes(37, edges)}.")
    elif args.reflected_kernel:
        for i, edges in enumerate(circulant_bases()):
            nullity, result, voltages = reflected_kernel(37, edges)
            print(f"Reflected case {i}: nullity {nullity}; exhaustive result {result}.", flush=True)
            if voltages is not None:
                witness = lift(voltages, 5, reflected=True)
                assert no_four_cycles(185, witness) and all(len(row) == 12 for row in adjacent(185, witness))
                args.output.write_text("".join(f"{u} {v}\n" for u, v in sorted(witness)))
                print(f"Verified a 12-regular C4-free reflected lift: {args.output}", flush=True)
                break
    elif args.generate:
        cases = screen(circulant_bases())
        print(f"Generated {len(cases)} labeled non-vertex-transitive degree-12 bases of max codegree <= 5.")
        print(f"Linear obstruction: {dict(Counter(case[0] for case in cases))} (True means refuted).")
        for i, (closed, rank, cycles, edges) in enumerate(cases):
            print(f"Switch case {i}: rank {rank}, {cycles} squares, linear refutation {closed}.")
            (args.generate / f"base-{i}.edges").write_text("".join(f"{u} {v}\n" for u, v in sorted(edges)))
    elif args.base or args.circulant is not None:
        edges = ({tuple(map(int, line.split())) for line in args.base.read_text().splitlines()}
                 if args.base else circulant_bases()[args.circulant])
        solve(edges, args.permutation, args.reflected, None if args.until_decision else args.seconds,
              args.budget, args.output)
    else:
        parser.error("choose --verify, --affine, --reflected-kernel, --generate, --base or --circulant")
