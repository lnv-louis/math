from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from random import Random

from rewire185_seeds import check, write_seed
from sidon_screen import adjacency
from verify import polarity
from verify_above_polarity import repaired_graphs


def greedy(adj, candidates, rng):
    candidates = list(candidates)
    rng.shuffle(candidates)
    candidates.sort(key=lambda e: sum(len(adj[v]) for v in e))
    for a, b in candidates:
        if b not in adj[a] and not any(adj[x] & adj[b] for x in adj[a]):
            adj[a].add(b)
            adj[b].add(a)


def remove_vertices(adj, rng, tries=40):
    def sample():
        keep = set(range(len(adj)))
        degrees = list(map(len, adj))
        while len(keep) > 185:
            def cost(v):
                loss = sum(degrees[u] <= 12 for u in adj[v] & keep)
                return loss - max(0, 12-degrees[v]) + 2*rng.random()

            v = min(keep, key=cost)
            keep.remove(v)
            for u in adj[v] & keep:
                degrees[u] -= 1
        return sum(max(0, 12-degrees[v]) for v in keep), set(range(len(adj))) - keep

    return min((sample() for _ in range(tries)), key=lambda p: p[0])[1]


def generate(out):
    rng = Random(552185)
    sources = list(repaired_graphs())
    folder = Path(__file__).parent
    for row in (folder / "above_polarity_sidon.tsv").read_text().splitlines()[1:]:
        order, marks = row.split("\t")
        order = int(order)
        if 186 <= order <= 200:
            sources.append((order, adjacency([order], list(map(int, marks.split(","))))))
    for row in (folder / "sidon_screen.tsv").read_text().splitlines()[1:]:
        order, group, marks, _ = row.split("\t")
        if int(order) == 192:
            sources.append((192, adjacency(list(map(int, group.split(","))), list(map(int, marks.split(","))))))
    for order, adj in sorted(sources):
        path = out / f"sum-{order}.edges"
        write_seed(path, adj, remove_vertices(adj, rng))
        check(path)
    order, edges = polarity(13)
    base = [set() for _ in range(185)]
    for a, b in edges:
        base[a].add(b)
        base[b].add(a)
    for trial in range(3):
        adj = [v.copy() for v in base]
        trim = rng.sample(sorted(edges), 8+trial*4)
        for a, b in trim:
            adj[a].remove(b)
            adj[b].remove(a)
        greedy(adj, ((a, b) for b in range(order, 185) for a in range(b)), rng)
        path = out / f"er13-{trial}.edges"
        write_seed(path, adj, set())
        check(path)
    for trial in range(2):
        adj = [set() for _ in range(185)]
        greedy(adj, combinations(range(185), 2), rng)
        path = out / f"greedy-{trial}.edges"
        write_seed(path, adj, set())
        check(path)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("out", type=Path)
    generate(parser.parse_args().out)
