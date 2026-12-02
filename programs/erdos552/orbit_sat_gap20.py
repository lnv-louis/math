from argparse import ArgumentParser
from array import array
from collections import Counter
from contextlib import nullcontext
from itertools import combinations
from math import isqrt
from pathlib import Path

from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

from gap20 import stats
from repair185 import adjacent


class OrbitModel:
    def __init__(self, bases, sheets, elementary=False):
        self.bases, self.sheets = bases, sheets
        self.n = n = bases*sheets
        if elementary:
            assert sheets == 9

            def add(x,y):
                return (x%3+y%3)%3 + 3*((x//3+y//3)%3)
        else:
            def add(x,y):
                return (x+y)%sheets

        neg = [next(y for y in range(sheets) if add(x,y) == 0) for x in range(sheets)]
        self.edge_id = [array("i",[0])*n for _ in range(n)]
        self.orbits = {}
        self.description = {}
        self.pairs = []
        for u in range(bases):
            for v in range(u,bases):
                ids = {}
                for r in range(sheets):
                    if u == v and (r == 0 or r > neg[r]):
                        continue
                    x = len(self.description)+1
                    ids[r] = x
                    self.description[x] = u,v,r
                    for i in range(sheets):
                        a, b = u*sheets+i, v*sheets+add(i,r)
                        self.edge_id[a][b] = self.edge_id[b][a] = x
                self.orbits[u,v] = ids
                low = range(1,sheets) if u == v else range(sheets)
                self.pairs.extend((u*sheets,v*sheets+r) for r in low if u != v or r <= neg[r])
        self.pool = IDPool(start_from=len(self.description)+1)

    def edges(self, selected):
        return {(u,v) for u in range(self.n) for v in range(u+1,self.n)
                if self.edge_id[u][v] in selected}

    def conflicts(self, selected):
        adj = adjacent(self.n, self.edges(selected))
        cuts = set()
        for u,v in self.pairs:
            paths = [frozenset((self.edge_id[u][w],self.edge_id[v][w])) for w in adj[u] & adj[v]]
            cuts.update(tuple(sorted(a | b)) for a,b in combinations(paths,2))
        return cuts

    def eager(self):
        indicators = {}
        for u,v in self.pairs:
            paths = Counter()
            for w in range(self.n):
                a,b = self.edge_id[u][w],self.edge_id[v][w]
                if not a or not b:
                    continue
                if a == b:
                    p = a
                else:
                    key = (min(a,b),max(a,b))
                    p = indicators.get(key)
                    if p is None:
                        p = indicators[key] = self.pool.id()
                        yield [-a,-b,p]
                paths[p] += 1
            for p,count in paths.items():
                if count > 1:
                    yield [-p]
            yield from CardEnc.atmost(list(paths),1,vpool=self.pool).clauses

    def degrees(self, minimum):
        for u in range(self.bases):
            terms = Counter(x for x in self.edge_id[u*self.sheets] if x)
            lits = list(terms)
            for x,multiplicity in terms.items():
                for _ in range(1,multiplicity):
                    y = self.pool.id()
                    yield [-x,y]
                    yield [x,-y]
                    lits.append(y)
            if len(lits) < minimum:
                yield []
            else:
                yield from CardEnc.atleast(lits,minimum,vpool=self.pool).clauses

    def multiplicities(self, profile):
        n = self.bases
        if (n,self.sheets) != (9,47):
            raise ValueError("The explicit multiplicity profiles use nine fibers of size 47")
        extras = ({*[(u,u+1) for u in range(0,8,2)], (0,8)} if profile == "vertical" else
                  {tuple(sorted((u,(u+1)%n))) for u in range(n)} |
                  {(0,4),(1,5),(2,6),(3,7),(4,8)})
        return {(u,v): int(profile == "vertical") if u == v else 2 + ((u,v) in extras)
                for u,v in self.orbits}

    def weights(self, profile):
        if profile == "open":
            for (u,v), ids in self.orbits.items():
                yield from CardEnc.atmost(list(ids.values()), 1 if u == v else 7, vpool=self.pool).clauses
            return
        counts = self.multiplicities(profile)
        for (u,v),ids in self.orbits.items():
            yield from CardEnc.equals(list(ids.values()),counts[u,v],vpool=self.pool).clauses
            if u == 0 and v != 0:
                yield [ids[0]]
        if profile == "vertical":
            yield [self.orbits[0,0][1]]
        else:
            yield [self.orbits[0,1][1]]


class QuotientPacking:
    def __init__(self, model):
        self.n, self.sheets, self.pool = model.bases, model.sheets, model.pool
        if self.sheets % 2 == 0:
            raise ValueError("This packing model uses odd-order abelian fibers")
        cap = (1+isqrt(4*self.sheets-3))//2
        self.rows = {e: [self.pool.id() for _ in range(1 if e[0] == e[1] else cap)]
                     for e in model.orbits}

    def row(self, u, v):
        return self.rows[min(u,v),max(u,v)]

    def assumptions(self, counts):
        return [x if i < counts[e] else -x for e,row in self.rows.items()
                for i,x in enumerate(row)]

    def clauses(self, degree):
        def copies(x, count):
            for _ in range(count):
                y = self.pool.id()
                yield [-x,y], [x,-y], y

        for row in self.rows.values():
            yield from ([-b,a] for a,b in zip(row,row[1:]))
        for u in range(self.n):
            vertical = self.row(u,u)[0]
            deg = [vertical] + [x for v in range(self.n) if v != u for x in self.row(u,v)]
            diagonal = [vertical]
            for forward, reverse, x in copies(vertical,1):
                yield forward
                yield reverse
                deg.append(x)
            for v in range(self.n):
                if v == u:
                    continue
                for i,x in enumerate(self.row(u,v)):
                    for forward, reverse, y in copies(x,i):
                        yield forward
                        yield reverse
                        diagonal.append(y)
            if len(deg) < degree:
                yield []
            else:
                yield from CardEnc.atleast(deg,degree,vpool=self.pool).clauses
            yield from CardEnc.atmost(diagonal,(self.sheets-1)//2,vpool=self.pool).clauses
        for u,v in combinations(range(self.n),2):
            terms = []
            for w in range(self.n):
                left, right = self.row(u,w), self.row(v,w)
                for x in left:
                    for y in right:
                        for _ in range(2 if w in (u,v) else 1):
                            t = self.pool.id()
                            terms.append(t)
                            yield [-x,-y,t]
            yield from CardEnc.atmost(terms,self.sheets,vpool=self.pool).clauses

    def link(self, model):
        for e,row in self.rows.items():
            ids = list(model.orbits[e].values())
            with ITotalizer(lits=ids,ubound=len(row),top_id=self.pool.top) as total:
                self.pool.top = max(self.pool.top,total.top_id)
                yield from total.cnf.clauses
                for i,threshold in enumerate(row,1):
                    yield [-total.rhs[i-1],threshold]
                    yield from ([-threshold,*clause] for clause in
                                CardEnc.atleast(ids,i,vpool=self.pool).clauses)
                if len(total.rhs) > len(row):
                    yield [-total.rhs[len(row)]]


def verify_packing():
    checked = 0
    for bases,sheets in ((2,3),(2,5),(2,7),(3,3)):
        model = OrbitModel(bases,sheets)
        packing = QuotientPacking(model)
        ids = list(model.description)
        with Solver(name="cadical195",bootstrap_with=list(packing.clauses(2))+list(packing.link(model))) as solver:
            for mask in range(1<<len(ids)):
                selected = {x for i,x in enumerate(ids) if mask >> i & 1}
                counts = {e: sum(x in selected for x in row.values()) for e,row in model.orbits.items()}
                matrix = [[counts[min(u,v),max(u,v)]*(2 if u == v else 1)
                           for v in range(bases)] for u in range(bases)]
                expected = (max(matrix[u][u] for u in range(bases)) <= 2 and
                            min(map(sum,matrix)) >= 2 and
                            all(sum(x*(x-1) for x in row) <= sheets-1 for row in matrix) and
                            all(sum(x*y for x,y in zip(a,b)) <= sheets
                                for a,b in combinations(matrix,2)))
                args = [x if x in selected else -x for x in ids]
                assert solver.solve(assumptions=args) == expected
                if expected:
                    assert all(x in set(solver.get_model()) for x in packing.assumptions(counts))
                checked += 1
    print(f"{checked} small shift subsets agree with quotient packing arithmetic.")


def verify():
    cases = ((2,2,False), (3,2,False), (2,3,False), (2,4,False), (2,5,False),
             (1,9,False), (1,9,True))
    checked = 0
    for bases,sheets,elementary in cases:
        model = OrbitModel(bases,sheets,elementary)
        ids = list(model.description)
        degree_cases = (0,2,3)
        solvers = [Solver(name="cadical195", bootstrap_with=list(model.eager())+list(model.degrees(d)))
                   for d in degree_cases]
        try:
            for mask in range(1 << len(ids)):
                selected = {x for i,x in enumerate(ids) if (mask >> i) & 1}
                direct = set()
                for x in selected:
                    u,v,r = model.description[x]
                    for i in range(sheets):
                        j = ((i+r)%sheets if not elementary else
                             (i%3+r%3)%3 + 3*((i//3+r//3)%3))
                        direct.add(tuple(sorted((u*sheets+i,v*sheets+j))))
                assert model.edges(selected) == direct
                adj = adjacent(model.n,direct)
                free = all(len(a & b) < 2 for a,b in combinations(adj,2))
                assert (not model.conflicts(selected)) == free
                degree = min(map(len,adj))
                assumptions = [x if x in selected else -x for x in ids]
                for d,solver in zip(degree_cases,solvers):
                    assert solver.solve(assumptions=assumptions) == (free and degree >= d)
                checked += 1
        finally:
            for solver in solvers:
                solver.delete()
    print(f"{checked} exhaustive orbit subsets match both SAT encodings and direct full-lift checks on {len(cases)} small actions.")


def run(args):
    model = OrbitModel(args.bases,args.sheets,args.elementary)
    packing = QuotientPacking(model) if args.packing_cubes else None
    generators = [model.degrees(args.degree)]
    if args.profile != "open" or (args.bases,args.sheets) == (9,47):
        generators.append(model.weights(args.profile))
    if args.mode == "eager":
        generators.append(model.eager())
    if packing and args.profile == "open":
        generators.append(packing.link(model))
    path = args.output
    saved = path.with_suffix(".cuts")
    pending = set()
    if args.mode == "lazy":
        header = f"# {args.bases} {args.sheets} {int(args.elementary)}\n".encode()
        if not saved.exists():
            saved.write_bytes(header)
        with saved.open("r+b") as checkpoint:
            if checkpoint.readline() != header:
                raise ValueError(f"Incompatible orbit action in {saved}")
            for line in checkpoint:
                if not line.endswith(b"\n"):
                    checkpoint.truncate(checkpoint.tell()-len(line))
                    break
                pending.add(tuple(map(int,line.split())))
    base_count = 0
    master_context = (Solver(name="cadical195",bootstrap_with=packing.clauses(args.degree))
                      if packing else nullcontext())
    with Solver(name="cadical195") as solver, master_context as master:
        if master and args.profile != "open":
            if not master.solve(assumptions=packing.assumptions(model.multiplicities(args.profile))):
                print("Result: False; fixed profile violates quotient packing.", flush=True)
                return
            print("Fixed profile satisfies quotient packing.", flush=True)
        for clauses in generators:
            for clause in clauses:
                solver.add_clause(clause)
                base_count += 1
        for cut in sorted(pending):
            solver.add_clause([-x for x in cut])
        print(f"{args.profile} {args.mode}: {len(model.description)} orbit variables, "
              f"{base_count} initial clauses, {len(pending)} saved four-cycle cuts.", flush=True)
        models = 0
        undecided = 0
        outcome = None
        with saved.open("a") if args.mode == "lazy" else open("/dev/null","w") as checkpoint:
            for cube in range(args.packing_cubes if master and args.profile == "open" else 1):
                assumptions = []
                if master and args.profile == "open":
                    master.conf_budget(args.budget)
                    status = master.solve_limited()
                    if status is False:
                        outcome = None if undecided else False
                        break
                    if status is None:
                        break
                    assignment = set(master.get_model())
                    counts = {e: sum(x in assignment for x in row) for e,row in packing.rows.items()}
                    assumptions = packing.assumptions(counts)
                    master.add_clause([-x for x in assumptions])
                    print(f"Packing cube {cube+1}: {''.join(map(str,counts.values()))}.", flush=True)
                first = solver.accum_stats()["conflicts"]
                outcome = None
                for _ in range(args.models):
                    left = args.budget-(solver.accum_stats()["conflicts"]-first)
                    if left <= 0:
                        break
                    solver.conf_budget(left)
                    status = solver.solve_limited(assumptions=assumptions)
                    if status is not True:
                        outcome = status
                        break
                    selected = {x for x in solver.get_model() if x in model.description}
                    models += 1
                    bad = model.conflicts(selected)
                    if not bad:
                        edges = model.edges(selected)
                        tmp = path.with_suffix(".tmp")
                        tmp.write_text("".join(f"{u} {v}\n" for u,v in sorted(edges)))
                        assert stats(tmp,model.n)[0] >= args.degree
                        tmp.replace(path)
                        outcome = True
                        break
                    assert args.mode == "lazy" and not (pending & bad)
                    for cut in sorted(bad):
                        solver.add_clause([-x for x in cut])
                        checkpoint.write(" ".join(map(str,cut))+"\n")
                    checkpoint.flush()
                    pending.update(bad)
                    if models%100 == 0:
                        print(f"{models} orbit candidates; {len(pending)} cuts; "
                              f"{solver.accum_stats()['conflicts']} conflicts.", flush=True)
                if not assumptions or outcome is True:
                    break
                undecided += outcome is None
                print(f"Packing cube {cube+1} result: {outcome}; {models} cumulative candidates; "
                      f"{solver.accum_stats()['conflicts']-first} cube conflicts.", flush=True)
                outcome = None
        print(f"Result: {outcome}; {models} orbit candidates; "
              f"{len(pending)} cuts; {solver.accum_stats()['conflicts']} conflicts.", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--bases", type=int, default=9)
    parser.add_argument("--sheets", type=int, default=47)
    parser.add_argument("--degree", type=int, default=19)
    parser.add_argument("--elementary", action="store_true")
    parser.add_argument("--profile", choices=("open","vertical","loopless"), default="open")
    parser.add_argument("--mode", choices=("eager","lazy"), default="lazy")
    parser.add_argument("--budget", type=int, default=1500000)
    parser.add_argument("--models", type=int, default=2000)
    parser.add_argument("--packing-cubes", type=int, default=0,
                        help="enumerate this many packing-feasible quotient profiles before shift solves")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if min(args.bases,args.sheets,args.degree,args.budget,args.models) < 1 or args.packing_cubes < 0:
        parser.error("bounds must be positive except that zero disables packing cubes")
    if args.verify:
        verify()
        verify_packing()
    if args.output is not None:
        run(args)
