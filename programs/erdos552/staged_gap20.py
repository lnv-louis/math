from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, count, product
from pathlib import Path
import json

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from gap20 import stats
from repair185 import adjacent
from voltage185 import forest
from voltage_gap20 import check_quotient


def path_groups(n, edges):
    adj = adjacent(n, edges)
    for u, v in combinations(range(n), 2):
        middle = sorted(adj[u] & adj[v])
        if len(middle) > 1:
            yield [((min(u,w), max(u,w)), 1 if u < w else -1,
                    (min(w,v), max(w,v)), 1 if w < v else -1) for w in middle]


class Formula:
    def __init__(self, edges, gauge):
        self.pool = IDPool()
        self.clauses = []
        self.edges = self.voltages(edges, gauge)

    def voltages(self, edges, gauge):
        result = {e: self.ternary() for e in sorted(edges)}
        self.clauses.extend([result[e][0]] for e in gauge)
        return result

    def ternary(self):
        row = [self.pool.id() for _ in range(3)]
        self.clauses.append(row)
        self.clauses.extend([-a,-b] for a,b in combinations(row,2))
        return row

    def add(self, x, a, y, b, carry=0):
        row = self.ternary()
        self.clauses.extend([-u,-v,row[(a*i+b*j+carry)%3]]
                            for i,u in enumerate(x) for j,v in enumerate(y))
        return row


def balance(n, edges, joint=None):
    gauge = list(forest(adjacent(n, edges)))
    formula = Formula(edges, gauge)
    highs = formula.voltages(edges, gauge) if joint is not None else None
    for group in path_groups(n, edges):
        rows = [formula.add(formula.edges[e], a, formula.edges[f], b)
                for e,a,f,b in group]
        for column in zip(*rows):
            encode = CardEnc.equals if len(group) == 9 else CardEnc.atmost
            formula.clauses.extend(encode(list(column), 3, vpool=formula.pool).clauses)
        if len(group) == 9:
            total = rows[0]
            for row in rows[1:]:
                total = formula.add(total, 1, row, 1)
            formula.clauses.append([total[0]])
        if highs is not None:
            digits = []
            for e,a,f,b in group:
                pair = formula.add(highs[e], a, highs[f], b)
                if joint:
                    carry = formula.ternary()
                    formula.clauses.extend([-x,-y,carry[((a*i+b*j)//3)%3]]
                                           for i,x in enumerate(formula.edges[e])
                                           for j,y in enumerate(formula.edges[f]))
                    pair = formula.add(pair, 1, carry, 1)
                digits.append(pair)
            for (x,y),(h,k) in zip(combinations(rows,2), combinations(digits,2)):
                formula.clauses.extend([-a,-b,-c,-d] for a,b in zip(x,y) for c,d in zip(h,k))
    formula.highs = highs
    return formula


def extension(n, residue, cyclic):
    formula = Formula(residue, forest(adjacent(n, residue)))
    for group in path_groups(n, residue):
        bins = [[], [], []]
        for e,a,f,b in group:
            low = a*residue[e]+b*residue[f]
            bins[low%3].append((e,a,f,b,low//3 if cyclic else 0))
        for bucket in bins:
            rows = [formula.add(formula.edges[e], a, formula.edges[f], b, carry)
                    for e,a,f,b,carry in bucket] if len(bucket) > 1 else []
            for x,y in combinations(rows,2):
                formula.clauses.extend([-u,-v] for u,v in zip(x,y))
    return formula


def labels(rows, solver):
    model = set(solver.get_model())
    return {e: next(i for i, v in enumerate(row) if v in model)
            for e,row in rows.items()}


def lifted(residue, high=None, cyclic=False):
    size = 3 if high is None else 9
    for (u,v), r in residue.items():
        h = high[u,v] if high is not None else 0
        for i in range(size):
            j = ((i+r)%3 if size == 3 else
                 (i+r+3*h)%9 if cyclic else
                 (i%3+r)%3 + 3*(i//3+h)%9)
            yield size*u+i, size*v+j


def max_codegree(n, edges):
    adj = adjacent(n, edges)
    return max((len(a & b) for a,b in combinations(adj,2)), default=0)


def limited(solver, budget):
    if not budget:
        return solver.solve()
    solver.conf_budget(budget)
    return solver.solve_limited()


def write_witness(path, n, group, residue, high, cyclic):
    output = path.with_suffix(f".{group}.witness.edges")
    tmp = output.with_suffix(".tmp")
    tmp.write_text("".join(f"{u} {v}\n" for u,v in sorted(lifted(residue, high, cyclic))))
    assert stats(tmp, 9*n)[0] >= 19
    tmp.replace(output)
    print(f"Verified degree-19 witness: {output}", flush=True)


def joint_run(path, budget, group):
    n = 47
    edges = check_quotient(path, n, 9)
    if edges is None:
        return
    cyclic = group == "Z9"
    formula = balance(n, edges, cyclic)
    print(f"{path.name}: joint {group}, {len(formula.clauses)} clauses.", flush=True)
    with Solver(name="cadical195", bootstrap_with=formula.clauses) as solver:
        result = limited(solver, budget)
        print(f"Joint {group}: {result}, {solver.accum_stats()['conflicts']} conflicts.", flush=True)
        if result:
            write_witness(path, n, group, labels(formula.edges, solver),
                          labels(formula.highs, solver), cyclic)


def run(path, budget, ext_budget, cap):
    n = 47
    edges = check_quotient(path, n, 9)
    if edges is None:
        return
    formula = balance(n, edges)
    work = path.with_suffix(".staged.jsonl")
    digest = sha256(repr(tuple(formula.edges)).encode()).hexdigest()
    records = {}
    if work.exists():
        for line in work.read_text().splitlines():
            row = json.loads(line)
            if row["base"] != digest or len(row["residue"]) != len(formula.edges):
                raise ValueError(f"{work}: stale checkpoint for a different base")
            records[row["residue"]] = row
    print(f"{path.name}: {len(formula.edges)} edges, {len(formula.clauses)} balance clauses, "
          f"{len(records)} saved residues.", flush=True)

    def try_extensions(key, previous):
        residue = dict(zip(formula.edges, map(int, key)))
        assert max_codegree(3*n, lifted(residue)) <= 3
        record = {"residue": key, "base": digest}
        for group, cyclic in (("Z9", True), ("Z3xZ3", False)):
            if previous.get(group) == "unsat":
                record[group] = "unsat"
                continue
            ext = extension(n, residue, cyclic)
            with Solver(name="cadical195", bootstrap_with=ext.clauses) as s:
                result = limited(s, ext_budget)
                record[group] = "sat" if result else "unknown" if result is None else "unsat"
                record[f"{group}_conflicts"] = s.accum_stats()["conflicts"]
                if result:
                    write_witness(path, n, group, residue, labels(ext.edges,s), cyclic)
                    break
        records[key] = record
        tmp = work.with_suffix(".tmp")
        tmp.write_text("".join(json.dumps(row)+"\n" for row in records.values()))
        tmp.replace(work)
        print(f"Residue {len(records)}: " + ", ".join(
            f"{g} {record[g]} ({record.get(g+'_conflicts','cached')} conflicts)"
            for g in ("Z9","Z3xZ3") if g in record), flush=True)
        return "sat" in record.values()

    with Solver(name="cadical195", bootstrap_with=formula.clauses) as solver:
        for key, record in list(records.items()):
            if "sat" in record.values():
                return
            if "unknown" in record.values() and try_extensions(key, record):
                return
            solver.add_clause([-row[int(i)] for row,i in zip(formula.edges.values(),key)])
        for _ in (range(cap) if cap else count()):
            result = limited(solver, budget)
            if result is not True:
                print(f"Balance enumeration {'UNKNOWN' if result is None else 'EXHAUSTED'}; "
                      f"{len(records)} residues; {solver.accum_stats()['conflicts']} conflicts; "
                      f"{sum('unknown' in r.values() for r in records.values())} unresolved extensions.",
                      flush=True)
                return
            residue = labels(formula.edges, solver)
            key = "".join(map(str,residue.values()))
            if try_extensions(key, {}):
                return
            solver.add_clause([-formula.edges[e][i] for e,i in residue.items()])
        print(f"Residue cap reached: {len(records)} residues; "
              f"{solver.accum_stats()['conflicts']} balance conflicts.", flush=True)


def verify():
    universe = list(combinations(range(5), 2))
    cases = [(5, {e for i,e in enumerate(universe) if mask >> i & 1})
             for mask in (0, 109, 387, 699, 1023)]
    cases.append((10, {(u,v) for u in (0,1) for v in range(2,10)}))
    cases.append((11, {(u,v) for u in (0,1) for v in range(2,11)}))
    checked = 0
    for n, edges in cases:
        gauge = set(forest(adjacent(n,edges)))
        free = sorted(edges-gauge)
        formula = balance(n, edges)
        with Solver(name="cadical195", bootstrap_with=formula.clauses) as solver:
            for low in product(range(3), repeat=len(free)):
                residue = {**dict.fromkeys(gauge,0), **dict(zip(free,low))}
                admissible = max_codegree(3*n, lifted(residue)) <= 3
                assert solver.solve(assumptions=[formula.edges[e][i] for e,i in residue.items()]) == admissible
                if admissible and (len(free) < 7 or low == tuple(i%3 for i in range(len(free)))):
                    for cyclic in (False,True):
                        ext = extension(n, residue, cyclic)
                        brute = any(max_codegree(9*n, lifted(residue,
                                        {**dict.fromkeys(gauge,0), **dict(zip(free,high))},cyclic)) <= 1
                                    for high in product(range(3), repeat=len(free)))
                        with Solver(name="cadical195", bootstrap_with=ext.clauses) as s:
                            assert limited(s, 0) == brute
                            if brute:
                                assert max_codegree(9*n, lifted(residue, labels(ext.edges,s),cyclic)) <= 1
                        joint = balance(n, edges, cyclic)
                        with Solver(name="cadical195", bootstrap_with=joint.clauses) as s:
                            assert s.solve(assumptions=[joint.edges[e][i] for e,i in residue.items()]) == brute
                        checked += 1
    print(f"Gauge-fixed balance agrees with explicit intermediate lifts on {len(cases)} bases; "
          f"{checked} extension decisions agree with exhaustive high digits.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("base", type=Path, nargs="?")
    parser.add_argument("--budget", type=int, default=250000, help="balance conflicts per solve; 0 is uncapped")
    parser.add_argument("--extension-budget", type=int, default=250000, help="conflicts per extension; 0 is uncapped")
    parser.add_argument("--max-residues", type=int, default=100, help="new residues per invocation; 0 is uncapped")
    parser.add_argument("--joint", choices=("Z9", "Z3xZ3"))
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if min(args.budget, args.extension_budget, args.max_residues) < 0:
        parser.error("budgets and residue cap must be nonnegative")
    if args.verify:
        verify()
    if args.base:
        if args.joint:
            joint_run(args.base, args.budget, args.joint)
        else:
            run(args.base, args.budget, args.extension_budget, args.max_residues)
