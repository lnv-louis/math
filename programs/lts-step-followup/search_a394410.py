import argparse
import json
import multiprocessing
import time

import gmpy2


P = gmpy2.mpz(10432944231518126190458416657023933731548823182242327927044209)
STEP = 2 * P


def sieve_classes(limit, stride):
    assert limit < STEP + 1
    slope = STEP * stride
    primes = bytearray(b"\x01") * (limit + 1)
    for p in range(2, limit + 1):
        if not primes[p]:
            continue
        if p * p <= limit:
            primes[p * p :: p] = bytes((limit - p * p) // p + 1)
        if slope % p:
            yield p, -pow(int(slope % p), -1, p) % p


def worker(index, args, classes, results, stop):
    start_cpu = time.process_time()
    stride = 1 if args.all_k else 2
    lo = args.start + index * args.block
    while lo <= args.end and time.process_time() - start_cpu < args.cpu_seconds / args.workers:
        if stop.is_set():
            break
        hi = min(lo + args.block - 1, args.end)
        first_index = (lo + stride - 1) // stride
        keep = bytearray(b"\x01") * (hi // stride - first_index + 1)
        for p, residue in classes:
            first = (residue - first_index) % p
            if first < len(keep):
                keep[first::p] = bytes((len(keep) - 1 - first) // p + 1)
        tested = 0
        for i, retained in enumerate(keep):
            if not retained:
                continue
            k = stride * (first_index + i)
            q = STEP * k + 1
            tested += 1
            if gmpy2.powmod(P, P, q) == q - 1:
                # Check divisibility of the quotient even if q is composite.
                modulus = q * (P + 1)
                if gmpy2.powmod(P, P, modulus) == modulus - 1:
                    results.put(("factor", k, str(q)))
                    stop.set()
        results.put(("block", lo, hi, tested))
        lo += args.workers * args.block
    results.put(("done", time.process_time() - start_cpu))


def main():
    parser = argparse.ArgumentParser(description="Search q = 2kp+1 for a factor of Phi_(2p)(p).")
    parser.add_argument("--start", type=int, default=1_000_001)
    parser.add_argument("--end", type=int, default=10**12)
    parser.add_argument("--block", type=int, default=1_000_000)
    parser.add_argument("--sieve-limit", type=int, default=200_000)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--cpu-seconds", type=float, default=3600)
    parser.add_argument("--all-k", action="store_true", help="Disable the reciprocity filter on k.")
    args = parser.parse_args()
    if not (1 <= args.start <= args.end <= (P - 1) // 2):
        parser.error("require 1 <= start <= end <= (p - 1) / 2")
    if args.block <= 0 or args.workers <= 0 or args.cpu_seconds <= 0 or args.sieve_limit < 2:
        parser.error("block, worker count and CPU budget must be positive; sieve limit must be >= 2")

    classes = list(sieve_classes(args.sieve_limit, 1 if args.all_k else 2))
    results = multiprocessing.Queue()
    stop = multiprocessing.Event()
    processes = [
        multiprocessing.Process(target=worker, args=(i, args, classes, results, stop))
        for i in range(args.workers)
    ]
    for process in processes:
        process.start()
    counts = {}
    cpu = []
    factors = {}
    frontier = args.start - 1
    tested = 0
    while len(cpu) < args.workers:
        item = results.get(timeout=max(120, args.cpu_seconds))
        if item[0] == "done":
            cpu.append(item[1])
        elif item[0] == "factor":
            _, k, q = item
            factors[k] = q
            print(json.dumps({"factor": q, "k": k}), flush=True)
        else:
            _, lo, hi, count = item
            counts[lo] = (hi, count)
            if frontier + 1 in counts:
                while frontier + 1 in counts:
                    frontier, count = counts.pop(frontier + 1)
                    tested += count
                print(json.dumps({"through_k": frontier, "tested": tested}), flush=True)
    for process in processes:
        process.join()
        if process.exitcode != 0:
            raise RuntimeError(f"worker exited with status {process.exitcode}")
    print(json.dumps({
        "start_k": args.start,
        "through_k": frontier,
        "tested": tested,
        "out_of_prefix_tested": sum(count for _, count in counts.values()),
        "factors": factors,
        "worker_cpu_seconds": round(sum(cpu), 2),
    }))


if __name__ == "__main__":
    main()
