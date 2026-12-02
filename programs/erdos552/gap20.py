from argparse import ArgumentParser
from itertools import combinations, product
from math import exp
from pathlib import Path
from random import Random


def polarity(r):
    if r == 23:
        add = lambda a, b: (a+b) % r
        mul = lambda a, b: a*b % r
    else:
        assert r == 25
        add = lambda a, b: (a+b) % 5 + 5*((a//5+b//5) % 5)
        mul = lambda a, b: (a%5*(b%5)+2*(a//5)*(b//5)) % 5 + 5*((a%5*(b//5)+a//5*(b%5)) % 5)
    points = [(1, a, b) for a, b in product(range(r), repeat=2)]
    points += [(0, 1, b) for b in range(r)] + [(0, 0, 1)]
    adj = [set() for _ in points]
    for (i, (a, b, c)), (j, (x, y, z)) in combinations(enumerate(points), 2):
        if add(add(mul(a, x), mul(b, y)), mul(c, z)) == 0:
            adj[i].add(j)
            adj[j].add(i)
    assert len(adj) == r*r+r+1 and set(map(len, adj)) == {r, r+1}
    check_graph(adj)
    return adj


def check_graph(adj):
    for v, row in enumerate(adj):
        assert v not in row and all(v in adj[w] for w in row)
        seen = set()
        for w in row:
            others = adj[w] - {v}
            assert not seen & others
            seen |= others
    return min(map(len, adj)), sum(max(0, 19-len(row)) for row in adj)


def stats(path, n, sheets=0, simple=False):
    adj = [set() for _ in range(n)]
    for line in path.read_text().splitlines():
        a, b = map(int, line.split())
        assert 0 <= a < b < n and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    if sheets:
        assert n % sheets == 0

        def step(v):
            return v - v % sheets + (v+1) % sheets

        for v, row in enumerate(adj):
            assert {step(w) for w in row} == adj[step(v)]
            fibers = [w // sheets for w in row]
            assert v // sheets not in fibers
            assert not simple or len(set(fibers)) == len(fibers)
    return check_graph(adj)


def seed(adj, n, rng, steps):
    kept = list(range(len(adj)))
    removed = []
    degrees = list(map(len, adj))
    active = set(kept)
    short = lambda d: max(0, 19-d)
    penalty = lambda d: 8*short(d)+short(d)**2
    while len(kept) > n:
        def cost(v):
            return sum(penalty(degrees[w]-1)-penalty(degrees[w]) for w in adj[v] & active) - penalty(degrees[v])

        v = min(rng.sample(kept, 40), key=lambda v: (cost(v), degrees[v]))
        for w in adj[v]:
            degrees[w] -= 1
        kept.remove(v)
        active.remove(v)
        removed.append(v)
    best = active.copy()
    deficit = record = sum(short(degrees[v]) for v in active)
    for t in range(steps):
        i, j = rng.randrange(len(kept)), rng.randrange(len(removed))
        u, v = kept[i], removed[j]
        plus = adj[v] - adj[u]
        minus = adj[u] - adj[v]
        new_d = degrees[v] - (u in adj[v])
        diff = penalty(new_d)-penalty(degrees[u])
        gain = short(new_d)-short(degrees[u])
        for changed, delta in ((plus, 1), (minus, -1)):
            for w in changed & active - {u}:
                d = degrees[w]
                diff += penalty(d+delta)-penalty(d)
                gain += short(d+delta)-short(d)
        temperature = 1+16*(1-t/steps)**2
        if diff > 0 and rng.random() >= exp(-diff/temperature):
            continue
        for w in plus:
            degrees[w] += 1
        for w in minus:
            degrees[w] -= 1
        kept[i], removed[j] = v, u
        active.remove(u)
        active.add(v)
        deficit += gain
        if deficit < record:
            record = deficit
            best = active.copy()
    chosen = sorted(best)
    pos = {v: i for i, v in enumerate(chosen)}
    graph = [{pos[w] for w in adj[v] & best} for v in chosen]
    assert check_graph(graph)[1] == record
    return graph


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("order", type=int, choices=(422, 423))
    parser.add_argument("path", type=Path)
    parser.add_argument("--host", type=int, choices=(23, 25))
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--steps", type=int, default=50000)
    parser.add_argument("--sheets", type=int, default=0)
    parser.add_argument("--simple", action="store_true")
    args = parser.parse_args()
    if args.host:
        adj = seed(polarity(args.host), args.order, Random(args.seed), args.steps)
        args.path.write_text("".join(f"{v} {w}\n" for v, row in enumerate(adj) for w in sorted(row) if v < w))
    degree, deficit = stats(args.path, args.order, args.sheets, args.simple)
    print(f"{args.path.name}: N={args.order}, minimum degree {degree}, total deficit {deficit}, no C4.")
