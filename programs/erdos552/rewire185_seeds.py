from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from verify_above_polarity import noncyclic184, repaired_graphs


def write_seed(path, adj, removed):
    kept = {v: i for i, v in enumerate(v for v in range(len(adj)) if v not in removed)}
    edges = [(i, kept[w]) for v, i in kept.items() for w in sorted(adj[v] & kept.keys()) if v < w]
    path.write_text("".join(f"{u} {v}\n" for u, v in edges))


def check(path):
    adj = [set() for _ in range(185)]
    for line in path.read_text().splitlines():
        u, v = map(int, line.split())
        assert 0 <= u < v < 185 and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    deficit = sum(max(0, 12-len(row)) for row in adj)
    twice_cycles = sum(len(a & b)*(len(a & b)-1)//2 for a, b in combinations(adj, 2))
    assert twice_cycles % 2 == 0
    print(f"{path.name}: deficit {deficit}, cycles {twice_cycles//2}")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path, nargs="?")
    parser.add_argument("--check", type=Path, nargs="+")
    args = parser.parse_args()
    if args.directory:
        write_seed(args.directory / "184-plus.edges", [*noncyclic184(), set()], set())
        write_seed(args.directory / "188-minus.edges", dict(repaired_graphs())[188], {0, 2, 26})
    if args.check:
        for path in args.check:
            check(path)
