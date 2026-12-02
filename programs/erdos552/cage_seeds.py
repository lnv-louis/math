import argparse
import csv
from collections import Counter
from itertools import combinations, product
from pathlib import Path

from verify_gap import verify


CASES = {
    196: (11, "k12_g5_n203.g6"),
    225: (11, "k13_g5_n226.g6"),
    576: (19, None),
    1156: (29, None),
    1225: (29, None),
    1296: (29, None),
}


def write_graph(path, order, edges):
    with path.open("w") as out:
        print(order, file=out)
        for u, v in sorted(edges):
            print(u, v, file=out)


def decode_graph6(path):
    header = b">>graph6<<"
    for line in path.read_bytes().splitlines():
        s = [c-63 for c in line.removeprefix(header)]
        if not s:
            continue
        assert all(0 <= x < 64 for x in s)
        if s[0] == 63:
            assert len(s) >= 4 and s[1] < 63
            n, body = 4096*s[1]+64*s[2]+s[3], s[4:]
        else:
            n, body = s[0], s[1:]
        bits = [b >> i & 1 for b in body for i in range(5, -1, -1)]
        pairs = [(u, v) for v in range(n) for u in range(v)]
        assert len(pairs) <= len(bits) <= len(pairs)+5
        assert not any(bits[len(pairs):])
        return n, [edge for edge, bit in zip(pairs, bits) if bit]
    raise ValueError("empty graph6 file")


def amalgam(q):
    vectors = list(product(range(q), repeat=2))[1:]
    size = len(vectors)
    index = {v: i for i, v in enumerate(vectors)}
    generator = next(g for g in range(2, q)
                     if len({pow(g, i, q) for i in range(q-1)}) == q-1)
    edges = set()
    for i, (x, y) in enumerate(vectors):
        for a in range(q):
            if y:
                b = (1-a*x)*pow(y, -1, q) % q
                edges.add((i, size+index[a, b]))
            else:
                edges.add((i, size+index[pow(x, -1, q), a]))
        for offset, g in ((0, generator), (size, generator**2)):
            j = index[x*g % q, y*g % q]
            edges.add((min(i, j)+offset, max(i, j)+offset))
    return 2*size, edges


def parents(n):
    q, graph6 = CASES[n]
    yield f"L{q}", q+2, None
    if n == 576:
        yield "L17", 19, None
    if graph6:
        yield graph6.removesuffix(".g6"), int(graph6.split("_")[0][1:]), graph6


def generate(directory):
    generated = set()
    for n in CASES:
        for label, k, name in parents(n):
            if label in generated:
                continue
            order, edges = decode_graph6(directory/name) if name else amalgam(k-2)
            path = directory/f"{label}.edges"
            write_graph(path, order, edges)
            assert verify(path) == (order, k, order*k//2)
            assert degree_counts(path, order) == {k: order}
            neighbors = [set() for _ in range(order)]
            for u, v in edges:
                neighbors[u].add(v)
                neighbors[v].add(u)
            assert all(not neighbors[u] & neighbors[v] for u, v in edges)
            generated.add(label)
    print(f"Verified {len(generated)} regular girth-at-least-five parents for C4 and degrees.")


def degree_counts(path, order):
    degree = [0]*order
    for line in path.read_text().splitlines()[1:]:
        u, v = map(int, line.split())
        degree[u] += 1
        degree[v] += 1
    return Counter(degree)


def compare(directory, baseline):
    with baseline.open() as inp:
        polarity = {int(row["N"]): int(row["baseline_delta"])
                    for row in csv.DictReader(inp)}
    print("N,parent,parent_order,parent_degree,deletion_delta,deletion_edges,"
          "repair_delta,repair_edges,repair_degree_counts,polarity_delta")
    for n in CASES:
        for label, k, _ in parents(n):
            parent_order, parent_degree, _ = verify(directory/f"{label}.edges")
            assert parent_degree == k
            base = directory/f"{n}-{label}-baseline.edges"
            edited = directory/f"{n}-{label}-edited.edges"
            n1, d1, e1 = verify(base)
            n2, d2, e2 = verify(edited)
            assert n1 == n2 == n and (d2, e2) >= (d1, e1)
            bc, ec = degree_counts(base, n), degree_counts(edited, n)
            assert min(bc) == d1 and sum(d*c for d, c in bc.items()) == 2*e1
            assert min(ec) == d2 and sum(d*c for d, c in ec.items()) == 2*e2
            counts = ";".join(f"{d}:{c}" for d, c in sorted(ec.items()))
            print(f"{n},{label},{parent_order},{k},{d1},{e1},{d2},{e2},"
                  f"{counts},{polarity[n]}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("workdir", type=Path)
    parser.add_argument("--baseline", type=Path)
    args = parser.parse_args()
    if args.baseline:
        compare(args.workdir, args.baseline)
    else:
        generate(args.workdir)


if __name__ == "__main__":
    main()
