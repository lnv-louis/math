import csv
import sys
from itertools import combinations, product
from math import isqrt, sqrt
from random import Random

from deficit_table import SOURCE_PROOF_NOT_TRACED, VALUES
from exact_min_degree import verify
from polarity_parents import classical, field_table, induced


PARENTS = (7, 8, 9, 11, 13)
DELETED_AT_100 = {
    1, 9, 10, 12, 13, 23, 24, 34, 35, 45, 56, 57, 67, 68, 78, 79, 89,
    90, 100, 101, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
    120, 121, 122,
}


def bounds(n):
    lower, upper = 0, (1 + isqrt(4*n-3)) // 2
    exact = {leaves: pair if isinstance(pair, tuple) else (pair, pair)
             for leaves, pair in enumerate(VALUES, 1) if leaves not in SOURCE_PROOF_NOT_TRACED}
    for q in (11, 13):
        for t in range(2, 2*((q+3)//4)+1, 2):
            exact[q*(q-1)-t] = (q*q-t, q*q-t)
        for t in range(2*((q+3)//4)+1):
            if t != 2*((q+3)//4)-1:
                exact[q*q-t] = (q*q+q+1-t, q*q+q+1-t)
        exact[q*q+1] = (q*q+q+2, q*q+q+2)
    for leaves in range(1, n+1):
        r_lower, r_upper = exact.get(leaves, (0, leaves+isqrt(leaves-1)+2))
        if r_lower > n:
            lower = max(lower, n-leaves)
        if r_upper <= n:
            upper = min(upper, n-leaves-1)
    if upper % 2 and n % 2 and (n-1)//(upper-1) == upper:
        upper -= 1
    return lower, upper


def pencil_order(q):
    _, mul = field_table(q)
    points = [(1, y, z) for y, z in product(range(q), repeat=2)]
    points += [(0, 1, z) for z in range(q)] + [(0, 0, 1)]
    lines = [[i for i, (_, y, z) in enumerate(points) if z == 0]]
    lines += [[i for i, (_, y, z) in enumerate(points) if z and y == mul(s, z)]
              for s in range(q)]
    assert [len(row) for row in lines] == [q+1] + [q]*q
    return [v for line in lines for v in line]


def induced_edges(rows, keep):
    return [(i, j) for i, j in combinations(range(len(keep)), 2)
            if keep[j] in rows[keep[i]]]


def deletion_samples(q, rows):
    order = pencil_order(q)
    best = {n: (0, []) for n in range(46, min(143, len(rows))+1)}
    rng = Random(q)
    for trial in range(41):
        live = set(range(len(rows)))
        absolute = {i for i, row in enumerate(rows) if i in row}
        neighbors = [row-{i} for i, row in enumerate(rows)]
        degrees = list(map(len, neighbors))
        while len(live) >= 46:
            n = len(live)
            d = min(degrees[i] for i in live)
            if n in best and d > best[n][0]:
                best[n] = d, sorted(live)
            if trial == 0:
                removed = order[len(order)-n]
            elif trial % 2 and absolute:
                removed = rng.choice(sorted(absolute))
            else:
                removed = min(sorted(live), key=lambda i: (
                    degrees[i], -sum(degrees[j] for j in neighbors[i] & live), rng.random()))
            live.remove(removed)
            absolute.discard(removed)
            for j in neighbors[removed]:
                degrees[j] -= 1
    return best


def hoffman_singleton():
    edges = []
    for i, j in product(range(5), repeat=2):
        edges.append(tuple(sorted((5*i+j, 5*i+(j+1)%5))))
        edges.append(tuple(sorted((25+5*i+j, 25+5*i+(j+2)%5))))
        edges.extend((5*i+j, 25+5*k+(j+i*k)%5) for k in range(5))
    return edges


def degree(n, edges):
    counts = [0]*n
    for a, b in edges:
        counts[a] += 1
        counts[b] += 1
    d = min(counts)
    verify(n, d, edges)
    return d


def main():
    parents = {q: classical(q) for q in PARENTS}
    for q, rows in parents.items():
        assert all(len(row) == q+1 for row in rows)
        assert all(len(a & b) == 1 for a, b in combinations(rows, 2))
        assert all(i in rows[j] for i, row in enumerate(rows) for j in row)
    samples = {q: deletion_samples(q, rows) for q, rows in parents.items()}

    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("N", "lower", "upper", "deficit_lower", "deficit_upper",
                     "sampled_parent_q", "sampled_parent_delta", "verified_delta", "reported_exact"))
    for n in range(46, 144):
        q, sampled, keep = max(((q, *samples[q][n]) for q in PARENTS if n in samples[q]),
                               key=lambda item: item[1])
        assert degree(n, induced_edges(parents[q], keep)) == sampled
        verified = sampled
        if n == 50:
            verified = max(verified, degree(n, hoffman_singleton()))
        if n == 100:
            keep = sorted(set(range(len(parents[11]))) - DELETED_AT_100)
            assert len(keep) == n
            verified = max(verified, degree(n, induced_edges(parents[11], keep)))
        lo, hi = bounds(n)
        lo = max(lo, verified)
        assert lo <= hi, (n, lo, hi)
        reported = {46: 6, 59: 7}.get(n, "")
        writer.writerow((n, lo, hi, f"{sqrt(n)-hi:.6f}", f"{sqrt(n)-lo:.6f}",
                         q, sampled, verified, reported))

    for n, q, d in ((48, 7, 7), (50, 7, 7), (50, 8, 7), (131, 11, 11)):
        keep = induced(parents[q], n, d, 200000)
        status = "budget" if keep is None else ("SAT" if keep else "UNSAT")
        print(f"PG(2,{q}) orthogonal, N={n}, target {d}: {status}", file=sys.stderr)


if __name__ == "__main__":
    main()
