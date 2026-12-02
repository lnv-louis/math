import argparse
import csv
import json
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


DIRECTORY = Path(__file__).resolve().parent


def inspect(path):
    lines = iter(path.read_text().splitlines())
    n = int(next(lines))
    masks = [0]*n
    neighbors = [[] for _ in range(n)]
    for line in lines:
        a, b = map(int, line.split())
        assert 0 <= a < b < n and not (masks[a] >> b & 1)
        masks[a] |= 1 << b
        masks[b] |= 1 << a
        neighbors[a].append(b)
        neighbors[b].append(a)
    assert all((common := a & b) & (common-1) == 0 for a, b in combinations(masks, 2))

    two_step = [0]*n
    for a, row in enumerate(neighbors):
        for b in row:
            two_step[a] |= masks[b]
    for a, row in enumerate(neighbors):
        three_step = 0
        for b in row:
            three_step |= two_step[b]
        # A length-three walk between distinct nonadjacent endpoints is simple.
        assert (three_step | masks[a] | (1 << a)) == (1 << n)-1, (n, a)

    degrees = list(map(len, neighbors))
    triangles = sum(any(masks[a] & masks[b] for b in row) for a, row in enumerate(neighbors))
    return n, min(degrees), max(degrees), sum(degrees)//2, triangles


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("modes", nargs="+", choices=("uniform", "balance", "triangles", "witness"))
    args = parser.parse_args()
    binary = str(args.binary.resolve())
    with (DIRECTORY/"gap-results.csv").open() as f:
        targets = {int(r["N"]): int(r["baseline_delta"]) for r in csv.DictReader(f)}
    print("N,mode,seed,min_degree,max_degree,edges,triangle_covered,baseline_delta", flush=True)
    with TemporaryDirectory() as tmp:
        witness = Path(tmp)/"witness.edges"
        output = Path(tmp)/"process.edges"
        edges = json.loads((DIRECTORY/"min-degree-sat-witnesses.json").read_text())["27"]
        witness.write_text("27\n"+"".join(f"{a} {b}\n" for a, b in edges))
        for n, baseline in targets.items():
            for mode in args.modes:
                for seed in range(552, 560):
                    cmd = [binary, str(n), mode, str(seed), str(output)]
                    if mode == "witness":
                        cmd.append(str(witness))
                    run(cmd, check=True)
                    order, low, high, size, triangles = inspect(output)
                    assert order == n and (mode not in ("triangles", "witness") or triangles == n)
                    print(f"{n},{mode},{seed},{low},{high},{size},{triangles},{baseline}", flush=True)


if __name__ == "__main__":
    main()
