import argparse
from itertools import combinations
from math import isqrt
from threading import Timer

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def verified(order, degree, edges):
    neighbors = [set() for _ in range(order)]
    for u, v in edges:
        assert 0 <= u < v < order
        neighbors[u].add(v)
        neighbors[v].add(u)
    assert all(len(row) >= degree for row in neighbors)
    assert all(len(a & b) <= 1 for a, b in combinations(neighbors, 2))


def forbid_repeated_wedges(cnf, variables, rows):
    wedges = {}
    for row in rows:
        for (a, x), (b, y) in combinations(sorted(row.items()), 2):
            wedges.setdefault((a, b), []).append((x, y))
    for pairs in wedges.values():
        fixed = sum(x is True and y is True for x, y in pairs)
        if fixed > 1:
            cnf.append([])
        elif fixed:
            cnf.extend([-v for v in pair if v is not True] for pair in pairs
                       if any(v is not True for v in pair))
        elif len(pairs) > 1:
            centers = []
            for x, y in pairs:
                if x is True or y is True:
                    centers.append(y if x is True else x)
                else:
                    z = variables.id()
                    cnf.append([-x, -y, z])
                    centers.append(z)
            cnf.extend(CardEnc.atmost(centers, 1, vpool=variables,
                                      encoding=EncType.seqcounter).clauses)


def unrestricted(order, degree, matching, *, wedges=False):
    variables = IDPool()
    edges = {pair: variables.id(pair) for pair in combinations(range(order), 2)}

    def edge(u, v):
        return edges[min(u, v), max(u, v)]

    fixed = {}
    if matching is not None:
        root_neighbors = list(range(1, degree + 1))
        pairs = set(zip(root_neighbors[:2 * matching:2], root_neighbors[1:2 * matching:2]))
        fixed.update({edge(0, v): v <= degree for v in range(1, order)})
        fixed.update({edge(u, v): (u, v) in pairs for u, v in combinations(root_neighbors, 2)})
        after = degree + 1
        for u in root_neighbors:
            size = degree - 1 - (u <= 2 * matching)
            for v in range(after, after + size):
                fixed.update({edge(w, v): w == u for w in root_neighbors})
            after += size
        assert after <= order

    cnf = CNF()
    cnf.extend([[var if value else -var] for var, value in fixed.items()])
    max_degree = (order - 1) // (degree - 1) if degree > 1 else order - 1
    for v in range(order):
        row = [edge(u, v) for u in range(order) if u != v]
        occupied = sum(fixed.get(var, False) for var in row)
        free = [var for var in row if var not in fixed]
        lower, upper = degree - occupied, max_degree - occupied
        if upper < max(lower, 0) or lower > len(free):
            cnf.append([])
        else:
            if lower > 0:
                cnf.extend(CardEnc.atleast(free, lower, vpool=variables,
                                            encoding=EncType.seqcounter).clauses)
            if upper < len(free):
                cnf.extend(CardEnc.atmost(free, upper, vpool=variables,
                                           encoding=EncType.seqcounter).clauses)
    if wedges:
        rows = [dict() for _ in range(order)]
        for (u, v), var in edges.items():
            value = fixed.get(var, var)
            if value is not False:
                rows[u][v] = rows[v][u] = value
        forbid_repeated_wedges(cnf, variables, rows)
    else:
        for a, b, c, d in combinations(range(order), 4):
            for cycle in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
                row = [edge(u, v) for u, v in zip(cycle, cycle[1:] + cycle[:1])]
                if not any(fixed.get(var) is False for var in row):
                    cnf.append([-var for var in row if var not in fixed])
    return cnf, lambda model: [pair for pair, var in edges.items() if var in model]


def polarity(order, degree, q):
    if q < 3 or q % 2 == 0 or any(q % p == 0 for p in range(3, isqrt(q) + 1, 2)):
        raise ValueError('polarity mode requires an odd prime')
    points = [(1, x, y) for x in range(q) for y in range(q)]
    points += [(0, 1, y) for y in range(q)] + [(0, 0, 1)]
    ids = list(range(1, len(points) + 1))
    edges = []
    neighbors = {i: [] for i in ids}
    for i, j in combinations(ids, 2):
        x, y, z = points[i - 1]
        a, b, c = points[j - 1]
        if (x * c + z * a - 2 * y * b) % q == 0:
            edges.append((i, j))
            neighbors[i].append(j)
            neighbors[j].append(i)
    variables = IDPool(start_from=len(points) + 1)
    cnf = CardEnc.equals(ids, order, vpool=variables, encoding=EncType.seqcounter)
    for i, row in neighbors.items():
        if len(row) < degree:
            cnf.append([-i])
        elif degree:
            local = CardEnc.atleast(row, degree, vpool=variables, encoding=EncType.seqcounter)
            cnf.extend([[-i, *clause] for clause in local.clauses])

    def extract(model):
        relabel = {v: i for i, v in enumerate(v for v in ids if v in model)}
        assert len(relabel) == order
        return [(relabel[u], relabel[v]) for u, v in edges if u in model and v in model]

    return cnf, extract


def solve(cnf, seconds, name):
    with Solver(name=name, bootstrap_with=cnf.clauses) as solver:
        timer = Timer(seconds, solver.interrupt)
        timer.start()
        try:
            status = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        return status, set(solver.get_model()) if status else None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('n', type=int)
    parser.add_argument('order', type=int)
    parser.add_argument('--polarity', type=int, metavar='ODD_PRIME')
    parser.add_argument('--solver', choices=('m22', 'g4'), default='m22')
    parser.add_argument('--seconds', type=float, default=60, help='time limit per SAT case')
    args = parser.parse_args()
    n, order = args.n, args.order
    if not 0 < n <= order or args.seconds <= 0:
        parser.error('require 0 < n <= order and a positive time limit')
    degree = order - n
    if args.polarity is not None:
        if order > args.polarity ** 2 + args.polarity + 1:
            parser.error('order exceeds the polarity graph')
        cases = [(f'polarity q={args.polarity}', polarity(order, degree, args.polarity))]
    elif degree and order < degree * (degree + 1) + 1:
        cases = ((f'root matching={m}', unrestricted(order, degree, m))
                 for m in range(degree // 2 + 1) if order - 1 - degree >= degree * (degree - 1) - 2 * m)
    else:
        cases = [('unrestricted', unrestricted(order, degree, None))]
    incomplete = False
    for label, (cnf, extract) in cases:
        print(f'{label}: {cnf.nv} variables, {len(cnf.clauses)} clauses', flush=True)
        status, model = solve(cnf, args.seconds, args.solver)
        print('SAT' if status else 'TIMEOUT' if status is None else 'UNSAT')
        if status:
            edges = extract(model)
            verified(order, degree, edges)
            print(f'Verified witness: f({n}) > {order}; edges = {edges}')
            return
        incomplete |= status is None
    if incomplete:
        print('No decision')
    elif args.polarity is not None:
        print('No induced subgraph witness; no Ramsey upper bound')
    else:
        print(f'Unrestricted search: f({n}) <= {order}')


if __name__ == '__main__':
    main()
