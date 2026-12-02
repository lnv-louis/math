from argparse import ArgumentParser
from itertools import combinations
from math import comb, prod
from pathlib import Path

from sidon_screen import adjacency, deletion_prefix, factors, groups, templates
from verify_deficit_two_screen import retained_bounds


def br_excludes(n):
    return n % 4 in (1, 2) and any(p % 4 == 3 and e % 2 for p, e in factors(n))


def candidate_jobs():
    qs = [q for q in range(2, 151) if br_excludes(q+1) and br_excludes(q+2)]
    assert qs == [20, 68, 76, 92, 132, 140]
    return [(n, q-1, g) for q in qs for n in range(q*q+q+2, q*q+q+7) for g in groups(n)]


def sidon_jobs():
    jobs = candidate_jobs()
    rulers = list(templates(max(n for n, _, _ in jobs)))
    print(len(rulers))
    for n, marks in rulers:
        print(n, len(marks), *marks)
    for _, d, g in jobs:
        print(d, 350000 if d == 19 else 30000, len(g), *g)


def check_sidon(path):
    seen = set()
    hits = set()
    for row in path.read_text().splitlines():
        label, payload = row.split(":")
        n, d, no_loops, *g = map(int, label.split())
        g = tuple(g)
        job = (n, d, g)
        assert job not in seen and n == prod(g) and no_loops in (0, 1)
        seen.add(job)
        if payload:
            graph = adjacency(g, tuple(map(int, payload.split())))
            assert min(map(len, graph)) >= d
            for i in range(len(tuple(deletion_prefix(graph, d, 4)))+1):
                if n-i in ((d+1)*(d+2)+2, (d+1)*(d+2)+3):
                    hits.add(n-i)
    assert seen == set(candidate_jobs())
    print(f"Sidon pilot: {len(seen)} host/group jobs, target orders recovered: {sorted(hits)}.")


def check_small():
    # Boza §3, Ramsey values for 1..37 leaves; the next is at least 45.
    ramsey = (
        4, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23,
        24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
    )
    mu = {n: n-1-sum(r <= n for r in ramsey) for n in range(1, 45)}
    mu.update({45: 6, 46: 6, 47: 6, 48: 7, 49: 6})
    for name, col in (("census.tsv", 3), ("near-extremal.tsv", 1),
                      ("filtered.tsv", 4), ("late_windows.tsv", 2)):
        for row in Path(__file__).with_name(name).read_text().splitlines()[1:]:
            fields = row.split()
            assert mu[int(fields[0])] == int(fields[col])
    print("Exact mu through 49:", " ".join(str(mu[n]) for n in range(1, 50)))
    hits = []
    for q in range(2, 7):
        orders = [q*q+q+1+s for s in range(3)]
        print(f"q={q}: N={orders}, mu={[mu[n] for n in orders]}.")
        hits.extend((q, n) for n in orders[1:] if mu[n] >= q-1 and br_excludes(q+1))
    assert hits == [(5, 32), (5, 33)]
    retained = retained_bounds()
    for q, expected in ((9, (8, 8)), (10, (9, 9, 10)), (12, (11, 11, 12))):
        orders = range(q*q+q+(2 if q == 9 else 1), q*q+q+4)
        degrees = tuple(retained[n] for n in orders)
        assert degrees == expected
        print(f"q={q}: N={list(orders)}, verified lower bounds {list(degrees)}.")


def check_lifts():
    n, degree, fibers = 47, 20, 9
    mask = (1 << n)-1
    pairs = [(1 << i) | (1 << (n-i)) for i in range(1, (n+1)//2)]
    valid = 0
    for steps in combinations(pairs, degree//2):
        row = sum(steps)
        valid += all((row & ((row << d) & mask | row >> (n-d))).bit_count() <= fibers
                     for d in range(1, (n+1)//2))
    assert valid == 0
    print(f"Order {n}, degree {degree}: {valid} of {comb(len(pairs), degree//2)} "
          f"circulants pass codegree <= {fibers}.")


def check_deletion_bound():
    for q, excluded in ((20, False), (68, True), (76, True), (92, True)):
        r = q+3
        v = r*r+r+1
        for s in (1, 2):
            n = q*q+q+1+s
            left = (q-1)*v-(r+1)*n
            assert (left > 0 and left*left > r*(v-n)**2) == excluded
    print("Order-(q+3) polarity deletion bound: excludes q=68,76,92 (both offsets), not q=20.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--sidon-jobs", action="store_true")
    parser.add_argument("--sidon-result", type=Path)
    args = parser.parse_args()
    if args.sidon_jobs:
        sidon_jobs()
    else:
        check_small()
        check_lifts()
        check_deletion_bound()
        if args.sidon_result:
            check_sidon(args.sidon_result)
