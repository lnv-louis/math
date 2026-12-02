import argparse
import json
from itertools import combinations, product
from math import sqrt

from pysat.card import CardEnc
from pysat.solvers import Cadical195

from c4star_sat import clauses
from deficit_table import VALUES
from polarity_check import polarity


def literature_bounds(n):
    lo = hi = None
    for leaves, value in enumerate(VALUES[:39], 1):
        lower, upper = value if isinstance(value, tuple) else (value, value)
        if hi is None and upper > n:
            hi = n - leaves
        if lo is None and lower > n:
            lo = n - leaves
    return lo, hi


def root_partitions(n, d, degree):
    for triangles in range(degree//2, -1, -1):
        paired = 2*triangles
        capacity = n - 1 - degree
        minima = [d-2 if i < paired else d-1 for i in range(degree)]
        limits = [degree-2 if i < paired else degree-1 for i in range(degree)]
        if sum(minima) > capacity:
            continue
        for sizes in product(*(range(a,b+1) for a,b in zip(minima,limits))):
            if sum(sizes) > capacity:
                continue
            pairs = list(zip(sizes[:paired:2], sizes[1:paired:2]))
            singles = sizes[paired:]
            if (any(a > b for a,b in pairs) or pairs != sorted(pairs)
                    or singles != tuple(sorted(singles))):
                continue
            groups = {}
            next_vertex = degree+1
            for i, size in enumerate(sizes, 1):
                for v in range(next_vertex, next_vertex+size):
                    groups[v] = i
                next_vertex += size
            yield paired, groups


def sat_degree(n, d, budget):
    if n - 1 < d*(d-1):
        return "counting UNSAT", None, 0
    edges = {pair: i for i,pair in enumerate(combinations(range(n),2), 1)}
    formula = clauses(n, n-d)
    max_degree = min(n-1,(n-1)//(d-1))
    attempted = unknown = 0
    for degree in range(d, max_degree+1):
        bounded = formula.copy()
        if degree < n-1:
            for u in range(n):
                args = [edges[min(u,v),max(u,v)] for v in range(n) if u != v]
                enc = CardEnc.atmost(args, bound=degree, top_id=bounded.nv)
                bounded.extend(enc.clauses)
        with Cadical195(bootstrap_with=bounded) as solver:
            for paired, groups in root_partitions(n, d, degree):
                attempted += 1
                fixed = []
                for (u,v), lit in edges.items():
                    if u == 0:
                        on = v <= degree
                    elif v <= degree:
                        on = v <= paired and u % 2 == 1 and v == u+1
                    elif u <= degree:
                        on = groups.get(v) == u
                    else:
                        continue
                    fixed.append(lit if on else -lit)
                solver.conf_budget(budget)
                result = solver.solve_limited(assumptions=fixed)
                if result is True:
                    model = set(solver.get_model())
                    witness = [e for e, lit in edges.items() if lit in model]
                    verify(n, d, witness)
                    return "SAT", witness, attempted
                if result is None:
                    unknown += 1
    status = ("budget" if unknown else
              "SAT-solver UNSAT" if attempted else "root-counting UNSAT")
    return status, None, attempted


def verify(n, d, edges):
    neighbors = [set() for _ in range(n)]
    assert len(edges) == len(set(edges))
    for u,v in edges:
        assert 0 <= u < v < n
        neighbors[u].add(v)
        neighbors[v].add(u)
    assert all(len(row) >= d for row in neighbors)
    assert all(len(a & b) <= 1 for a,b in combinations(neighbors,2))


def polarity_rows(q):
    if q != 4:
        return polarity(q)[2]
    mult = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    points = [(1, a, b) for a,b in product(range(q), repeat=2)]
    points += [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
    return [{j for j,(a,b,c) in enumerate(points)
             if i != j and mult[x][c] ^ mult[y][b] ^ mult[z][a] == 0}
            for i,(x,y,z) in enumerate(points)]


def induced_exists(rows, n, d):
    v = len(rows)
    masks = [sum(1 << j for j in row) for row in rows]

    def search(live, forced):
        while live.bit_count() >= n:
            low = 0
            choices = live
            tightest = v
            to_split = 0
            while choices:
                bit = choices & -choices
                choices ^= bit
                score = (masks[bit.bit_length()-1] & live).bit_count()
                if score < d:
                    low |= bit
                elif not (forced & bit) and score < tightest:
                    tightest, to_split = score, bit
            if not low:
                if live.bit_count() == n:
                    return True
                if forced.bit_count() == n:
                    return all((masks[i] & forced).bit_count() >= d
                               for i in range(v) if forced >> i & 1)
                return (search(live ^ to_split, forced)
                        or search(live, forced | to_split))
            if low & forced:
                return False
            live ^= low
        return False

    return search((1 << v)-1, 0)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("start", type=int)
    parser.add_argument("end", type=int)
    parser.add_argument("--budget", type=int, default=8000)
    parser.add_argument("--witnesses")
    args = parser.parse_args()
    certified = {}
    print("N,lit_lower,lit_upper,sqrt_deficit,parent_q,induced_optimum,"
          "witness_search,upper_search,lower_branches,upper_branches", flush=True)
    for n in range(args.start, args.end+1):
        lo, hi = literature_bounds(n)
        if lo is None or lo != hi or lo < 2:
            raise ValueError(f"Exact reference range unsupported at N={n}")
        low, witness, low_branches = sat_degree(n, lo, args.budget)
        high, _, high_branches = sat_degree(n, hi+1, args.budget)
        assert not low.endswith("UNSAT") and high != "SAT", n
        if witness is not None:
            certified[n] = witness
        q = next((q for q in (2,3,4,5) if q*q+q+1 >= n), None)
        baseline = ""
        if q is not None:
            rows = polarity_rows(q)
            assert all(len(a & b) <= 1 for a,b in combinations(rows,2))
            baseline = next(d for d in range(hi, -1, -1) if induced_exists(rows,n,d))
        print(f"{n},{lo},{hi},{sqrt(n)-lo:.6f},{q or ''},{baseline},"
              f"{low},{high},{low_branches},{high_branches}", flush=True)
    if args.witnesses:
        with open(args.witnesses, "w") as out:
            json.dump(certified, out, separators=(",", ":"))
            out.write("\n")


if __name__ == "__main__":
    main()
