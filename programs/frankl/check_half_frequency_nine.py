"""Search F10/F11's remaining nine-profile cases with Kissat and drat-trim."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from itertools import combinations, zip_longest
import json
import os
from pathlib import Path
import shutil
import subprocess
from threading import Event
from time import monotonic

from pysat.card import ITotalizer

from check_half_frequency_cubes import base, cubes, rows_of_size


def encode(width):
    # F10: half_filter_notMem, erase_mem_filter, eq_powerset, sdiff_pair_mem.
    variables, clauses = base(width)
    points = range(width)
    pairs = list(combinations(points, 2))
    row_vars = {p: (1 << p[0]) + (1 << p[1]) + 1 for p in pairs}

    isolated = []
    for a in points:
        incident = [v for p, v in row_vars.items() if a in p]
        # sdiff_pair_mem_of_mem: intersecting pairs would give a singleton.
        clauses.extend([-p, -q] for p, q in combinations(incident, 2))
        # eq_powerset_of_small_row_cover: some point has no incident pair.
        variables += 1
        isolated.append(variables)
        clauses.extend([-variables, -p] for p in incident)
    clauses.append(isolated)

    # eq_powerset_of_pair_induction and exists_crossed_count_of_pair:
    # each endpoint-avoiding slice of a present pair has an outside overload.
    # A slice avoiding a overloads i iff, among candidate rows avoiding a,
    # the number of present rows avoiding i plus absent rows containing i is
    # strictly below half of the candidate rows. Share each test across pairs.
    crossed = []
    witness = {}
    for a in points:
        for i in points:
            if a == i:
                continue
            literals = [
                -(s + 1) if s >> i & 1 else s + 1
                for s in range(1 << width)
                if not s >> a & 1
            ]
            half = len(literals) // 2
            with ITotalizer(lits=literals, ubound=half - 1, top_id=variables) as counter:
                crossed.extend(counter.cnf.clauses)
                witness[a, i] = -counter.rhs[half - 1]
                variables = counter.top_id
    for (a, b), p in row_vars.items():
        for endpoint in (a, b):
            crossed.append([-p] + [witness[endpoint, i] for i in points if i not in (a, b)])
    return variables, clauses, crossed


def search_cubes(width):
    partitions = list(cubes(width))
    yield from partitions[:-1]
    no_small_row = partitions[-1]
    quads = rows_of_size(width, 4)
    for j, q in enumerate(quads):
        yield no_small_row + [-r - 1 for r in quads[:j]] + [q + 1]
    yield no_small_row + [-r - 1 for r in quads]


def write_cnf(path, variables, nclauses, body, units):
    with path.open("w") as out:
        out.write(f"p cnf {variables} {nclauses + len(units)}\n")
        out.write(body)
        out.writelines(f"{u} 0\n" for u in units)


def counterexample(output, width):
    model = {}
    limit = 1 << width
    for line in output.splitlines():
        if line.startswith("v "):
            for literal in map(int, line.split()[1:]):
                if 0 < abs(literal) <= limit:
                    if model.setdefault(abs(literal), literal > 0) != (literal > 0):
                        raise ValueError("contradictory model")
    if len(model) != limit:
        raise ValueError("incomplete model")
    family = {v - 1 for v, present in model.items() if present}
    if not family or any(a | b not in family for a in family for b in family):
        raise ValueError("not a nonempty union-closed family")
    profiles = [frozenset(s for s in family if s >> i & 1) for i in range(width)]
    if any(2 * len(p) > len(family) for p in profiles):
        raise ValueError("over half frequency")
    # A block cube has one independent block per distinct nonempty profile.
    if len(family) == 1 << len(set(profiles) - {frozenset()}):
        raise ValueError("block cube")
    if not all(profiles) or len(set(profiles)) != width:
        raise ValueError("model is not on the full separating quotient")
    return sorted(family)


def run_process(command, output, deadline, stop):
    start = monotonic()
    with output.open("w") as log, subprocess.Popen(
        command, stdout=log, stderr=subprocess.STDOUT
    ) as proc:
        while proc.poll() is None:
            remaining = deadline - monotonic()
            if remaining <= 0 or stop.wait(min(remaining, 0.1)):
                proc.kill()
                proc.wait()
                return None, round(monotonic() - start, 3)
    return proc.returncode, round(monotonic() - start, 3)


def check_cube(cnf, proof, deadline, stop, solve_seconds=None):
    solve_log = cnf.with_suffix(".solve")
    check_log = cnf.with_suffix(".check")
    solve_deadline = deadline if solve_seconds is None else min(deadline, monotonic() + solve_seconds)
    status, solve_time = run_process(["kissat", "-q", cnf, proof], solve_log, solve_deadline, stop)
    result = {"cube": cnf.stem, "solve_seconds": solve_time}
    if status is None:
        return dict(result, status="stopped" if stop.is_set() else "solve-timeout")
    if status == 10:
        stop.set()
        try:
            family = counterexample(solve_log.read_text(), 9)
        except ValueError as exc:
            return dict(result, status="invalid-model", error=str(exc))
        cnf.with_suffix(".model.json").write_text(json.dumps(family) + "\n")
        return dict(result, status="sat", family=family)
    if status != 20 or "s UNSATISFIABLE" not in solve_log.read_text().splitlines():
        return dict(result, status="solver-error", exit_code=status)
    status, check_time = run_process(["drat-trim", cnf, proof], check_log, deadline, stop)
    result["check_seconds"] = check_time
    if status is None:
        return dict(result, status="unsat-unchecked" if stop.is_set() else "check-timeout")
    if status != 0 or "s VERIFIED" not in check_log.read_text().splitlines():
        return dict(result, status="check-error", exit_code=status)
    return dict(result, status="verified")


def positive_int(raw):
    value = int(raw)
    if value < 1:
        raise argparse.ArgumentTypeError("must be positive")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("outdir", type=Path, help="new directory for formulas, proofs and logs")
    parser.add_argument("--jobs", type=positive_int, default=len(os.sched_getaffinity(0)))
    parser.add_argument("--seconds", type=positive_int, default=9000)
    parser.add_argument("--solve-seconds", type=positive_int, help="maximum solve time per cube; excludes checking")
    parser.add_argument("--resume-not-run", action="store_true", help="attempt only not-run cubes from times.jsonl")
    args = parser.parse_args()
    for program in ("kissat", "drat-trim"):
        if shutil.which(program) is None:
            parser.error(f"{program} is not on PATH")
    start = monotonic()
    deadline = start + args.seconds
    log_path = args.outdir / "times.jsonl"
    try:
        if args.resume_not_run:
            previous = {
                record["cube"]: record["status"]
                for line in log_path.read_text().splitlines()
                for record in [json.loads(line)]
            }
        else:
            args.outdir.mkdir()
            previous = None
    except (OSError, ValueError, KeyError) as exc:
        parser.error(str(exc))

    width = 9
    variables, base_clauses, crossed = encode(width)
    base_variables = max(abs(lit) for clause in base_clauses for lit in clause)

    def dimacs(clauses):
        return "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)

    plain = (base_variables, len(base_clauses), dimacs(base_clauses))
    with_pair = (variables, len(base_clauses) + len(crossed), plain[2] + dimacs(crossed))
    partitions = list(search_cubes(width))
    npairs = len(rows_of_size(width, 2))
    nsmall = npairs + len(rows_of_size(width, 3))
    stop = Event()

    def worker(job):
        k, units = job
        cnf = args.outdir / f"c{k:03}.cnf"
        if stop.is_set() or monotonic() >= deadline:
            return {"cube": cnf.stem, "status": "not-run"}
        if not cnf.exists():
            nvars, nclauses, body = with_pair if k < npairs else plain
            write_cnf(cnf, nvars, nclauses, body, units)
        return check_cube(cnf, cnf.with_suffix(".drat"), deadline, stop, args.solve_seconds)

    jobs = list(enumerate(partitions))
    if previous is not None and set(previous) != {f"c{k:03}" for k, _ in jobs}:
        parser.error("times.jsonl does not describe the nine-profile cube split")
    groups = zip_longest(jobs[:npairs], jobs[npairs:nsmall], reversed(jobs[nsmall:]))
    scheduled = [
        job for group in groups for job in group
        if job is not None and (previous is None or previous[f"c{job[0]:03}"] == "not-run")
    ]
    print(
        f"{width} points, {len(scheduled)} of {len(partitions)} cubes, {args.jobs} jobs; "
        f"{plain[:2]} variables/clauses without pairs, {with_pair[:2]} with pairs",
        flush=True,
    )
    counts = Counter()
    with log_path.open("a" if args.resume_not_run else "w", buffering=1) as log:
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            pending = [pool.submit(worker, job) for job in scheduled]
            for future in as_completed(pending):
                result = future.result()
                counts[result["status"]] += 1
                print(json.dumps(result), file=log)
    print(f"{dict(counts)} in {monotonic() - start:.1f}s", flush=True)
    return 0 if counts["verified"] == len(scheduled) or counts["sat"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
