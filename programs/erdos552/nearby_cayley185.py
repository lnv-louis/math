from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver


def groups():
    for n in range(186, 197):
        for m in range(2, n):
            if n % m:
                continue
            r = n // m
            for a in range(2, m):
                if pow(a, r, m) != 1 or any(pow(a, j, m) < a for j in range(1, r) if gcd(r, j) == 1):
                    continue
                powers = [pow(a, y, m) for y in range(r)]

                def multiply(x, y, m=m, r=r, powers=powers):
                    return (x % m + powers[x//m] * (y % m)) % m + m*((x//m + y//m) % r)

                yield f"C{m}:C{r}({a})", [[multiply(x, y) for y in range(n)] for x in range(n)]

    for p, r in ((3, 7),):
        points = list(product(range(r), range(p), range(p), range(p)))
        index = {g: i for i, g in enumerate(points)}
        yield "Heisenberg(3)xC7", [
            [index[(a+d) % r, (x+u) % p, (y+v) % p, (z+w+x*v) % p]
             for d, u, v, w in points] for a, x, y, z in points]

    # Q8 = <i,j | i^4=1, j^2=i^2, ji=i^-1 j>.
    for factors in ((24,), (2, 12), (2, 2, 6), (2, 2, 2, 3)):
        points = list(product(range(2), range(4), *(range(m) for m in factors)))
        index = {g: i for i, g in enumerate(points)}
        yield f"Q8x{factors}", [
            [index[((b+c) % 2, (a+(-1)**b*d+2*b*c) % 4,
                    *((u+v) % m for u, v, m in zip(x, y, factors)))]
             for c, d, *y in points] for b, a, *x in points]

    perms = list(permutations(range(4)))
    for group, mult in (("A4", 16), ("S4", 8)):
        selected = [p for p in perms if group == "S4"
                    or sum(p[i] > p[j] for i, j in combinations(range(4), 2)) % 2 == 0]
        points = list(product(range(mult), selected))
        index = {g: i for i, g in enumerate(points)}
        yield f"{group}xC{mult}", [
            [index[(a+b) % mult, tuple(p[q[i]] for i in range(4))] for b, q in points]
            for a, p in points]


def clause_model(table, minimum):
    n = len(table)
    assert all(row[0] == i and table[0][i] == i and len(set(row)) == n
               for i, row in enumerate(table))
    inverse = [row.index(0) for row in table]
    orbits = [tuple(sorted({x, inverse[x]})) for x in range(1, n) if x <= inverse[x]]
    histogram = [set() for _ in range(n)]
    forbidden = set()
    for i, orbit in enumerate(orbits, 1):
        for j in range(i, len(orbits)+1):
            support = frozenset((i, j))
            pairs = product(orbit, orbits[j-1])
            if i != j:
                pairs = ((x, y) for x in (*orbit, *orbits[j-1])
                         for y in (orbits[j-1] if x in orbit else orbit))
            endpoints = [table[x][y] for x, y in pairs if table[x][y] != 0]
            if len(set(endpoints)) != len(endpoints):
                forbidden.add(support)
            else:
                for endpoint in endpoints:
                    histogram[endpoint].add(support)
    small = set(forbidden)
    for seen in histogram:
        for a, b in combinations((s for s in seen if s not in small), 2):
            both = a | b
            if all(frozenset((i, j)) not in small for i in both for j in both if i <= j):
                forbidden.add(both)
    clauses = [[-i for i in s] for s in sorted((tuple(sorted(s)) for s in forbidden))]
    pool = IDPool(start_from=len(orbits)+1)
    counted = []
    for i, orbit in enumerate(orbits, 1):
        counted.append(i)
        if len(orbit) == 2:
            j = pool.id()
            counted.append(j)
            clauses.extend([[i, -j], [-i, j]])
    clauses.extend(CardEnc.atleast(counted, minimum, vpool=pool).clauses)
    return orbits, clauses


def delete(adj, budget):
    n = len(adj)
    pool = IDPool(start_from=n+1)
    clauses = CardEnc.equals(list(range(1, n+1)), n-185, vpool=pool).clauses
    for v, row in enumerate(adj, 1):
        clauses.extend([v, *c] for c in CardEnc.atmost([u+1 for u in sorted(row)],
                       len(row)-12, vpool=pool).clauses)
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        s.conf_budget(budget)
        status = s.solve_limited()
        if status:
            removed = sorted(i-1 for i in s.get_model() if 1 <= i <= n)
            assert len(removed) == n-185 and min(len(row-set(removed)) for v, row in enumerate(adj)
                                                if v not in removed) >= 12
            print(f"Deleted vertices: {removed}", flush=True)
        return status


def search(table, budget, models):
    orbits, clauses = clause_model(table, 13)
    results = []
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        for _ in range(models):
            s.conf_budget(budget)
            status = s.solve_limited()
            if status is not True:
                return status, results
            chosen = {i for i in s.get_model() if 1 <= i <= len(orbits)}
            generators = {x for i in chosen for x in orbits[i-1]}
            adj = [{row[x] for x in generators} for row in table]
            assert all(len(row) >= 13 and v not in row for v, row in enumerate(adj))
            assert all(v in adj[u] for v, row in enumerate(adj) for u in row)
            assert all(len(a & b) <= 1 for a, b in combinations(adj, 2))
            result = delete(adj, budget)
            results.append((len(generators), result))
            if result:
                print(f"Generators: {sorted(generators)}", flush=True)
                return True, results
            s.add_clause([-i if i in chosen else i for i in range(1, len(orbits)+1)])
    return None, results


if __name__ == "__main__":
    parser = ArgumentParser(description="Bounded Cayley and deletion search at order 185.")
    parser.add_argument("--budget", type=int, default=3000)
    parser.add_argument("--models", type=int, default=3)
    parser.add_argument("--resume-log", type=Path, action="append", default=[],
                        help="skip models resolved in these earlier logs")
    args = parser.parse_args()
    resolved = set()
    for path in args.resume_log:
        for line in path.read_text().splitlines():
            case, sep, status = line.partition(": generator search ")
            if sep and (status.startswith("False;") or status.startswith("True;")):
                resolved.add(case)
    statuses, deletions = Counter(), Counter()
    for name, table in groups():
        case = f"N={len(table)} {name}"
        if case in resolved:
            continue
        status, results = search(table, args.budget, args.models)
        statuses[status] += 1
        deletions.update(result for _, result in results)
        print(f"{case}: generator search {status}; deletions {results}", flush=True)
    print(f"Generator searches: UNSAT {statuses[False]}, undecided {statuses[None]}, "
          f"successful deletion {statuses[True]}; deletion calls {sum(deletions.values())}.")
