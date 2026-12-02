from itertools import combinations
from math import floor, sqrt
from pathlib import Path


def verify(path):
    lines = iter(path.read_text().splitlines())
    n = int(next(lines))
    neighbors = [0] * n
    edges = 0
    for line in lines:
        u, v = map(int, line.split())
        assert 0 <= u < v < n and not neighbors[u] >> v & 1, (path, line)
        neighbors[u] |= 1 << v
        neighbors[v] |= 1 << u
        edges += 1
    for a, b in combinations(neighbors, 2):
        common = a & b
        assert common & (common - 1) == 0, (path, common)
    return n, min(x.bit_count() for x in neighbors), edges


def main():
    print("N,q,sqrtN,baseline_delta,baseline_edges,edited_delta,edited_edges,"
          "parent_spectral_delta_cap,degree_deficit,leaves,R_lower")
    cases = [(196, 16), (225, 16), (576, 25),
             (1156, 37), (1225, 37), (1296, 37)]
    for n, q in cases:
        order, baseline, base_edges = verify(Path(f"gap-{n}-q{q}-baseline.edges"))
        edited_order, degree, edges = verify(Path(f"gap-{n}-q{q}-edited.edges"))
        assert order == edited_order == n and (degree, edges) >= (baseline, base_edges)
        retained = n / (q*q+q+1)
        cap = floor((q+1)*retained + sqrt(q)*(1-retained))
        assert baseline <= cap
        print(f"{n},{q},{sqrt(n):.4f},{baseline},{base_edges},{degree},{edges},"
              f"{cap},{sqrt(n)-degree:.4f},{n-degree},{n+1}")


if __name__ == "__main__":
    main()
