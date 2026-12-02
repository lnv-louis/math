from argparse import ArgumentParser
from functools import cache
from itertools import product
from math import isqrt, prod
from pathlib import Path
import sys


ROOT = Path(__file__).parent
NEAR = 3


@cache
def partitions(n, lower=1):
    if not n:
        return ((),)
    return tuple((i, *tail) for i in range(lower, n+1)
                 for tail in partitions(n-i, i))


def factors(n):
    result = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            exponent = 0
            while n % p == 0:
                n //= p
                exponent += 1
            result.append((p, exponent))
        p += 1
    if n > 1:
        result.append((n, 1))
    return result


def groups(n):
    for primary in product(*(tuple(tuple(p**i for i in part) for part in partitions(a))
                             for p, a in factors(n))):
        rank = max(map(len, primary))
        padded = [(1,)*(rank-len(part)) + part for part in primary]
        yield tuple(map(prod, zip(*padded)))


def templates(limit):
    for p in range(3, isqrt(limit)+9):
        if factors(p) != [(p, 1)]:
            continue
        divisors = [r for r, _ in factors(p-1)]
        generator = next(g for g in range(2, p)
                         if all(pow(g, (p-1)//r, p) != 1 for r in divisors))
        yield p*(p-1), [i + (p-1)*((i-pow(generator, i, p)) % p) for i in range(p-1)]
        nonsquare = next(d for d in range(2, p) if pow(d,(p-1)//2,p) != 1)
        order = p*p - 1
        for a, b in product(range(p), repeat=2):
            if b == 0:
                continue
            x, y = 1, 0
            marks = []
            for i in range(order):
                if y == 1:
                    marks.append(i)
                x, y = (a*x+nonsquare*b*y) % p, (b*x+a*y) % p
                if (x, y) == (1, 0):
                    break
            if i+1 == order:
                yield order, marks
                break
        order = p*p+p+1
        for b, c in product(range(p), range(1, p)):
            if any((x**3+b*x+c) % p == 0 for x in range(p)):
                continue
            x, y, z = 1, 0, 0
            marks = []
            for i in range(order):
                if z == 0:
                    marks.append(i)
                x, y, z = (-c*z) % p, (x-b*z) % p, y
                if not (y or z):
                    break
            if i+1 == order:
                yield order, marks
                break


def jobs(targets):
    return {(host, isqrt(n)-1, group) for n in targets for host in range(n, n+NEAR+1)
            for group in groups(host)}


def write_jobs(targets):
    rulers = list(templates(max(targets))) if targets else []
    print(len(rulers))
    for n, marks in rulers:
        assert len({(a-b) % n for a in marks for b in marks if a != b}) == len(marks)*(len(marks)-1)
        print(n, len(marks), *marks)
    for n, k, group in sorted(jobs(targets)):
        steps = 18000 if n < 310 else 3500
        print(k, steps, len(group), *group)


def adjacency(group, marks):
    n = prod(group)
    assert len(marks) == len(set(marks)) and all(0 <= a < n for a in marks)
    coordinates = list(product(*(range(m) for m in reversed(group))))
    points = [x[::-1] for x in coordinates]
    index = {x: i for i, x in enumerate(points)}

    def subtract(a, b):
        return tuple((x-y) % m for x, y, m in zip(a, b, group))

    marks = [points[i] for i in marks]
    differences = {subtract(a, b) for a in marks for b in marks if a != b}
    assert len(differences) == len(marks)*(len(marks)-1)
    return [{index[subtract(a, x)] for a in marks} - {j} for j, x in enumerate(points)]


def deletion_prefix(adj, k, count):
    remaining = set(range(len(adj)))
    for _ in range(count):
        low = [adj[v] for v in remaining if len(adj[v] & remaining) == k]
        safe = remaining - set().union(*low)
        if not safe:
            break
        v = min(safe)
        remaining.remove(v)
        yield v


def select_witnesses(targets, result):
    seen = set()
    witnesses = {}
    direct = set()
    nearby = set()
    for row in result.read_text().splitlines():
        label, payload = row.split(":")
        host, k, _, *group = map(int, label.split())
        job = (host, k, tuple(group))
        assert job not in seen and host == prod(group)
        seen.add(job)
        if not payload:
            continue
        marks = tuple(map(int, payload.split()))
        adj = adjacency(group, marks)
        assert min(map(len, adj)) >= k
        deleted = tuple(deletion_prefix(adj, k, NEAR))
        for count in range(len(deleted)+1):
            order = host-count
            if order not in targets or k != isqrt(order)-1:
                continue
            entry = (tuple(group), marks, deleted[:count])
            (nearby if count else direct).add(order)
            if order not in witnesses or count < len(witnesses[order][2]):
                witnesses[order] = entry
    assert seen == jobs(targets)
    print(f"Search processed {len(seen)} jobs, including "
          f"{sum(len(tuple(groups(n))) for n in targets)} groups at the target orders; "
          f"{len(direct)} direct orders, {len(nearby-direct)} additional by deletion.",
          file=sys.stderr)
    return witnesses


def verify_witnesses(path=ROOT / "sidon_screen.tsv"):
    bounds = {}
    for line in path.read_text().splitlines()[1:]:
        n, group, marks, removed = line.split("\t")
        n = int(n)
        group = tuple(map(int, group.split(",")))
        adj = adjacency(group, tuple(map(int, marks.split(","))))
        excluded = set() if removed == "-" else set(map(int, removed.split(",")))
        assert excluded <= set(range(len(adj))) and n == len(adj)-len(excluded)
        degree = min(len(row-excluded) for v, row in enumerate(adj) if v not in excluded)
        assert n not in bounds and degree >= isqrt(n)-1
        bounds[n] = degree
    return bounds


if __name__ == "__main__":
    parser = ArgumentParser(description="Generate, collect, or verify Abelian Sidon search data.")
    parser.add_argument("mode", choices=("jobs", "collect", "verify"))
    parser.add_argument("--limit", type=int, default=3000)
    parser.add_argument("--result", type=Path)
    args = parser.parse_args()
    if args.mode == "verify":
        bounds = verify_witnesses()
        print(f"Verified {len(bounds)} Abelian Sidon certificates.")
    else:
        from extended_construction_screen import baseline_uncovered

        targets = set(baseline_uncovered(args.limit))
        if args.mode == "jobs":
            write_jobs(targets)
        else:
            if args.result is None:
                parser.error("collect requires --result")
            result = select_witnesses(targets, args.result)
            print("N\tfactors\tmarks\tdeleted")
            for n, entry in sorted(result.items()):
                print(n, *(",".join(map(str, values)) or "-" for values in entry), sep="\t")
