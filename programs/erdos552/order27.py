import json
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

from pynauty import Graph, autgrp

from exact_min_degree import verify
from polarity_parents import classical, moment_bounds


def quadrangle():
    def quadratic(x):
        a, b, c, d, e, f = x
        return (a*b+c*d+e+e*f+f) % 2

    points = [x for x in product(range(2), repeat=6) if any(x) and not quadratic(x)]
    rows = [{j for j, y in enumerate(points)
             if i != j and not quadratic(tuple(a ^ b for a, b in zip(x, y)))}
            for i, x in enumerate(points)]
    lines = list(triangles(rows))
    assert len(rows) == 27 and len(lines) == 45
    assert all(len(row) == 10 for row in rows)
    assert all(sum(u in rows[x] for u in line) == 1
               for line in lines for x in range(27) if x not in line)
    assert all(sum(i in line and j in line for line in lines) == 1
               for i, row in enumerate(rows) for j in row)
    return rows


def triangles(rows):
    for i, row in enumerate(rows):
        for j in sorted(x for x in row if x > i):
            for k in sorted(x for x in row & rows[j] if x > j):
                yield i, j, k


def quadrangle_roots(rows):
    generators = autgrp(Graph(len(rows), adjacency_dict=dict(enumerate(rows))))[0]
    remaining = {t for triangle in triangles(rows) for t in permutations(triangle)}
    while remaining:
        root = min(remaining)
        orbit = [root]
        remaining.remove(root)
        for t in orbit:
            for g in generators:
                image = tuple(g[i] for i in t)
                if image in remaining:
                    remaining.remove(image)
                    orbit.append(image)
        yield root


def polarity_roots(q, rows):
    points = [(1, x, y) for x, y in product(range(q), repeat=2)]
    points += [(0, 1, x) for x in range(q)] + [(0, 0, 1)]
    signs = [pow((2*x*z+y*y) % q, (q-1)//2, q) for x, y, z in points]
    roots = {}
    for tri in triangles(rows):
        for t in permutations(tri):
            signature = tuple(signs[i] for i in t)
            assert 0 not in signature
            roots.setdefault(signature, t)
    return roots.values()


def search(witness, host, roots, *, induced, admissible=None):
    n, v = len(witness), len(host)
    masks = [sum(1 << j for j in row) for row in host]
    full = (1 << v)-1
    if admissible is None:
        admissible = full
    excluded = [full ^ (masks[i] | (1 << i)) for i in range(v)]
    wanted = [sum(1 << j for j in row) for row in witness]
    image = [-1]*n
    calls = 0

    def place(domains, i, j):
        bit = 1 << j
        return {k: options & (masks[j] if wanted[i] >> k & 1 else
                              excluded[j] if induced else full ^ bit)
                for k, options in domains.items() if k != i}

    def visit(domains):
        nonlocal calls
        calls += 1
        if not domains:
            return image.copy()
        i = min(domains, key=lambda x: (domains[x].bit_count(), -len(witness[x]), x))
        options = domains[i]
        while options:
            bit = options & -options
            options ^= bit
            j = bit.bit_length()-1
            remaining = place(domains, i, j)
            if all(remaining.values()):
                image[i] = j
                answer = visit(remaining)
                if answer is not None:
                    return answer
        return None

    source = max(triangles(witness),
                 key=lambda t: (sum(len(witness[i]) for i in t), t))
    for root in roots:
        domains = dict.fromkeys(range(n), admissible)
        for i, j in zip(source, root, strict=True):
            assert domains[i] >> j & 1
            domains = place(domains, i, j)
            image[i] = j
        result = visit(domains)
        if result is not None:
            assert len(set(result)) == n
            for i, j in combinations(range(n), 2):
                edge = j in witness[i]
                hit = result[j] in host[result[i]]
                assert (edge == hit) if induced else (not edge or hit)
            return result, calls
    return None, calls


def main():
    edges = [tuple(e) for e in json.loads(Path(__file__).with_name(
        "min-degree-sat-witnesses.json").read_text())["27"]]
    n, d = 27, 5
    verify(n, d, edges)
    witness = [set() for _ in range(n)]
    for u, v in edges:
        witness[u].add(v)
        witness[v].add(u)
    tris = list(triangles(witness))
    assert set().union(*map(set, tris)) == set(range(n))
    print(f"Witness: degrees {dict(sorted(Counter(map(len, witness)).items()))}; "
          f"{len(tris)} triangles covering all vertices; "
          f"{sum(not witness[i] & witness[j] for i, j in combinations(range(n), 2))} uncovered pairs.",
          flush=True)

    slack = 2*len(edges)-n*d
    limit = moment_bounds(17, n, d)[0]
    assert slack == 3 > limit == 2
    print("Plane order 17: no embedding by integer moments (138 required; at most 137).", flush=True)

    for label, rows, induced in (("GQ(2,4) collinearity", quadrangle(), False),
                                 ("PG(2,19) orthogonal", classical(19), True)):
        host = [row-{i} for i, row in enumerate(rows)]
        roots = list(polarity_roots(19, host) if induced else quadrangle_roots(host))
        admissible = sum(1 << i for i in range(len(rows)) if i not in rows[i])
        result, calls = search(witness, host, roots, induced=induced, admissible=admissible)
        print(f"{label}: {len(roots)} triangle representatives, {calls} search nodes, "
              f"{result if result is not None else 'no embedding'}.", flush=True)


if __name__ == "__main__":
    main()
