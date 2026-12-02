from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from subprocess import check_output
from sys import executable

from rooted_cubes185 import layout, profiles, second_root_splits, valid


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
            cases = list(profiles(n, minimum, minimum, maximum))
            count = len(cases)
            indices = range(1 if minimum == 4 else count)
            for i in indices:
                command = [executable, "-B", str(script), "--order", str(n),
                           "--minimum", str(minimum), "--root", str(minimum),
                           "--case", str(i), "--work", str(args.work), "--kissat",
                           str(args.kissat), "--seconds", "20"]
                result = check_output(command, text=True)
                expected = "SAT" if minimum == 4 else "UNSAT"
                assert f"RESULT {expected} " in result, result
                deep = [check_output([*command, "--second-matches", str(m)], text=True)
                        for _, m, _ in second_root_splits(n, minimum, minimum, cases[i])]
                assert all("RESULT UNKNOWN " not in d for d in deep), deep
                assert any("RESULT SAT " in d for d in deep) == (minimum == 4), deep
        print(f"N={n}: recovered minimum degree 4 and excluded degree 5 ({count} rooted profiles).")
    print("Second-root split preserves all checked degree-4 and degree-5 decisions at orders 17–24.")
    check_local_relaxation()
