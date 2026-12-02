from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
from random import Random
from subprocess import run
from sys import executable
from time import monotonic

from rooted_cubes185 import local_obstruction, profiles, second_root_splits


def cubes():
    open_cubes, culled = [], 0
    for case, profile in enumerate(profiles(185, 13, 14, 15)):
        if local_obstruction(14, 13, 15, profile):
            continue
        for deep in second_root_splits(185, 13, 14, profile):
            if local_obstruction(14, 13, 15, profile, deep):
                culled += 1
            else:
                open_cubes.append((case, deep[1]))
    return open_cubes, culled


def solve(cube, args):
    case, matches = cube
    script = Path(__file__).with_name("rooted_cubes185.py")
    log = args.work / f"case-{case}-m{matches}-t{args.seconds}.log"
    started = monotonic()
    with log.open("w") as out:
        result = run([executable, "-B", str(script), "--case", str(case),
                      "--second-matches", str(matches), "--seconds", str(args.seconds),
                      "--work", str(args.work), "--kissat", str(args.kissat)],
                     stdout=out, stderr=out)
    last = log.read_text().splitlines()[-1:]
    state = last[0].split()[1] if not result.returncode and last and last[0].startswith("RESULT ") else "ERROR"
    return {"cube": cube, "state": state, "seconds": args.seconds,
            "elapsed": round(monotonic()-started, 2), "log": log.name}


if __name__ == "__main__":
    parser = ArgumentParser(description="Checkpointed pilot for deep order-185 structural cubes.")
    parser.add_argument("--kissat", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=30)
    parser.add_argument("--workers", type=int, default=12)
    parser.add_argument("--sample", type=int, default=50)
    parser.add_argument("--seed", type=int, default=552185)
    parser.add_argument("--count", action="store_true")
    args = parser.parse_args()
    available, culled = cubes()
    print(f"Deep cubes after second-root far/defect bounds: {len(available)+culled}; "
          f"branch-capacity closures: {culled}; open deep cubes: {len(available)}.", flush=True)
    if args.count:
        raise SystemExit
    if min(args.seconds, args.workers, args.sample) < 1 or args.sample > len(available):
        parser.error("require positive limits and a sample no larger than the open manifest")
    ordered = Random(args.seed).sample(available, args.sample)
    checkpoint = args.work / "results.jsonl"
    prior = {}
    if checkpoint.exists():
        for line in checkpoint.read_text().splitlines():
            record = json.loads(line)
            if (record["state"] in {"SAT", "UNSAT"}
                    or (record["state"] == "UNKNOWN" and record["seconds"] == args.seconds)):
                prior[tuple(record["cube"])] = record
    result = {cube: prior[cube] for cube in ordered if cube in prior}
    with checkpoint.open("a") as out, ThreadPoolExecutor(args.workers) as pool:
        work = {pool.submit(solve, cube, args): cube for cube in ordered if cube not in result}
        for job in as_completed(work):
            record = job.result()
            result[work[job]] = record
            out.write(json.dumps(record) + "\n")
            out.flush()
            print(json.dumps(record), flush=True)
    counts = Counter(record["state"] for record in result.values())
    mean = sum(record["elapsed"] for record in result.values())/len(ordered)
    projected = mean*len(available)/args.workers/3600
    print(f"Sample {len(ordered)}: {dict(sorted(counts.items()))}; mean {mean:.2f}s/cube; "
          f"projected capped sweep {projected:.2f}h on {args.workers} workers.", flush=True)
