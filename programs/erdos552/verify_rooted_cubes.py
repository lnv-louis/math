from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from subprocess import check_output
from sys import executable

from rooted_cubes185 import layout, profiles, valid


def check_local_relaxation():
    blocks, edges, _, far = layout(14, 13, 0, (0,)*14)
    for i, j in combinations(range(14), 2):
        if j != (i ^ 1):
            edges.update(zip(blocks[i], blocks[j]))
    edges.update((block[i], far+i) for block in blocks[:13] for i in (0, 1))
    assert valid(185, edges, 13, 14, 15, local_only=True)
    assert not valid(185, edges, 13, 14, 15)
    print("N=185: verified a degree-13 graph satisfying the local-only case 0 but containing outer C4s.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Verify rooted Kissat formulas against the known orders 17–24.")
    parser.add_argument("kissat", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    script = Path(__file__).with_name("rooted_cubes185.py")
    for n in range(17, 25):
        for minimum in (4, 5):
            maximum = minimum + (n-1-minimum*(minimum-1))//(minimum-1)
            count = len(list(profiles(n, minimum, minimum, maximum)))
            indices = range(1 if minimum == 4 else count)
            for i in indices:
                result = check_output([executable, "-B", str(script), "--order", str(n),
                                       "--minimum", str(minimum), "--root", str(minimum),
                                       "--case", str(i), "--work", str(args.work), "--kissat",
                                       str(args.kissat), "--seconds", "20"], text=True)
                expected = "SAT" if minimum == 4 else "UNSAT"
                assert f"RESULT {expected} " in result, result
        print(f"N={n}: recovered minimum degree 4 and excluded degree 5 ({count} rooted profiles).")
    check_local_relaxation()
