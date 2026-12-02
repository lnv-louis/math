import argparse
import os
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from itertools import combinations
from multiprocessing import get_context
from random import Random

from pysat.solvers import Solver

from search_graph import unrestricted, verified


SOLVERS = {}


def lookahead(solver, variables, depth, probes, rng, prefix=()):
    consistent, implied = solver.propagate(assumptions=list(prefix))
    if not consistent:
        return
    if depth == 0:
        yield prefix
        return
    fixed = set(map(abs, implied)) | set(map(abs, prefix))
    choices = [v for v in variables if v not in fixed]
    if not choices:
        yield prefix
        return
    best = None
    for var in rng.sample(choices, min(probes, len(choices))):
        branches = []
        for literal in (var, -var):
            branch = (*prefix, literal)
            ok, propagated = solver.propagate(assumptions=list(branch))
            if ok:
                branches.append((branch, len(propagated)))
        score = (2 - len(branches), min((n for _, n in branches), default=0),
                 sum(n for _, n in branches))
        if best is None or score > best[0]:
            best = (score, branches)
        if len(branches) < 2:
            break
    for branch, _ in best[1]:
        yield from lookahead(solver, variables, depth - 1, probes, rng, branch)


def conquer(job):
    matching, cube, budget = job
    solver, extract = SOLVERS[matching]
    solver.conf_budget(budget)
    status = solver.solve_limited(assumptions=list(cube))
    return status, extract(set(solver.get_model())) if status else None


def build(order, degree, matchings, depth, probes):
    # The edge variables are allocated first, in this same pair order.
    variables = [i for i, (u, _) in enumerate(combinations(range(order), 2), 1)
                 if u > degree]
    pending = []
    for matching in matchings:
        cnf, extract = unrestricted(order, degree, matching, wedges=True)
        solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)
        SOLVERS[matching] = solver, extract
        cubes = list(lookahead(solver, variables, depth, probes, Random(552 + (matching or 0))))
        print(f'Matching {matching}: {len(cubes)} cubes, {cnf.nv} variables, '
              f'{len(cnf.clauses)} clauses', flush=True)
        pending.append([(matching, cube) for cube in cubes])
    return [group[i] for i in range(max(map(len, pending))) for group in pending if i < len(group)]


def self_test():
    cases = 0
    for order in range(2, 7):
        for degree in range(1, order):
            matchings = [None] + [m for m in range(degree // 2 + 1)
                                  if order - 1 - degree >= degree * (degree - 1) - 2 * m]
            for matching in matchings:
                cnf, _ = unrestricted(order, degree, matching)
                with Solver(name='cadical195', bootstrap_with=cnf.clauses) as solver:
                    direct = solver.solve()
                cnf, extract = unrestricted(order, degree, matching, wedges=True)
                with Solver(name='cadical195', bootstrap_with=cnf.clauses) as solver:
                    cubes = list(lookahead(solver, list(range(1, order * (order - 1) // 2 + 1)),
                                           3, 4, Random(552)))
                    statuses = []
                    for cube in cubes:
                        status = solver.solve(assumptions=list(cube))
                        statuses.append(status)
                        if status:
                            verified(order, degree, extract(set(solver.get_model())))
                    assert direct == any(statuses)
                cases += 1
    print(f'Wedge cubing agrees with direct SAT on {cases} small formulas')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, default=os.cpu_count())
    parser.add_argument('--depth', type=int, default=3)
    parser.add_argument('--probes', type=int, default=5)
    parser.add_argument('--conflicts', type=int, default=100_000)
    parser.add_argument('--passes', type=int, default=1, help='0: keep retrying unresolved cubes')
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if min(args.jobs, args.probes, args.conflicts) < 1 or min(args.depth, args.passes) < 0:
        parser.error('invalid job, cubing, or budget limits')
    order, degree = 92, 9
    # The 459-edge upper bound forces a vertex of degree 9; its
    # neighborhood matching may have any size from 0 through 4.
    pending = build(order, degree, range(5), args.depth, args.probes)
    budget, pass_no = args.conflicts, 0
    print(f'Cubes ready: {len(pending)}; starting {args.jobs} workers', flush=True)
    with ProcessPoolExecutor(args.jobs, mp_context=get_context('fork')) as pool:
        while pending and (not args.passes or pass_no < args.passes):
            pass_no += 1
            tasks = {pool.submit(conquer, (matching, cube, budget)): (matching, cube)
                     for matching, cube in pending}
            left = []
            counts = Counter()
            for task in as_completed(tasks):
                matching, cube = tasks[task]
                status, edges = task.result()
                label = 'SAT' if status else 'BUDGET' if status is None else 'UNSAT'
                counts[label] += 1
                print(f'{label}: matching={matching}, cube={cube}, conflicts={budget}', flush=True)
                if status:
                    verified(order, degree, edges)
                    print(f'Verified witness: f(83) > 92; edges={edges}', flush=True)
                    for future in tasks:
                        future.cancel()
                    return
                if status is None:
                    left.append((matching, cube))
            print(f'Pass {pass_no}: {dict(counts)}', flush=True)
            pending, budget = sorted(left), 2 * budget
    print(f'No decision: {len(pending)} cubes unresolved' if pending else
          'All root cases excluded by solver (no proof logs exported)', flush=True)


if __name__ == '__main__':
    main()
