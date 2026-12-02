from itertools import combinations
from pysat.card import CardEnc
from pysat.formula import CNF
from pysat.solvers import Minisat22


def clauses(n, leaves):
    edge = {}
    next_var = 1
    for u, v in combinations(range(n), 2):
        edge[u, v] = next_var
        next_var += 1

    cnf = CNF()
    for a, b, c, d in combinations(range(n), 4):
        cycles = ((a, b, c, d), (a, b, d, c), (a, c, b, d))
        for cycle in cycles:
            cnf.append(
                [-edge[min(u, v), max(u, v)] for u, v in
                 zip(cycle, cycle[1:] + cycle[:1])]
            )

    minimum_degree = n - leaves
    for vertex in range(n):
        incident = [
            edge[min(vertex, other), max(vertex, other)]
            for other in range(n) if other != vertex
        ]
        cardinality = CardEnc.atleast(
            incident, bound=minimum_degree, top_id=next_var - 1,
        )
        cnf.extend(cardinality.clauses)
        next_var = max(next_var, cardinality.nv + 1)
    return cnf


def solve(n, leaves):
    formula = clauses(n, leaves)
    with Minisat22(bootstrap_with=formula.clauses) as solver:
        if not solver.solve():
            return False, None
        model = set(solver.get_model())
        true_edges = {
            edge for variable, edge in
            enumerate(combinations(range(n), 2), start=1)
            if variable in model
        }
    return True, true_edges


def main():
    for leaves, ramsey in enumerate((4, 4, 6, 7, 8, 9, 11, 12), start=1):
        n = ramsey - 1
        found, edges = solve(n, leaves)
        assert found, (n, leaves)
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        assert all(len(neighbors) >= n - leaves for neighbors in adj)
        assert all(len(x & y) <= 1 for x, y in combinations(adj, 2))
        assert solve(ramsey, leaves) == (False, None), (ramsey, leaves)
        print(f"n={leaves}: verified order-{n} graph; order-{ramsey} UNSAT",
              flush=True)


if __name__ == "__main__":
    main()
