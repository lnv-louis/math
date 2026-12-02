import csv
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import isqrt, prod
from pathlib import Path


def partitions(n, least=1):
    if not n:
        return 1
    return sum(partitions(n-i, i) for i in range(least, n+1))


def group_count(n):
    counts = []
    for p in range(2, n+1):
        exponent = 0
        while n % p == 0:
            exponent += 1
            n //= p
        if exponent:
            counts.append(partitions(exponent))
    assert n == 1
    return prod(counts)


def published_cyclic_size(n):
    thresholds = {3: 7, 4: 13, 5: 23, 6: 35, 7: 48, 8: 63, 9: 85, 10: 107}
    exceptions = {5: {21}, 6: {31}, 8: {57}, 9: {73, 80}, 10: {91}}
    assert 5 <= n < 111
    return max(k for k in range(2, 11)
               if n >= thresholds.get(k, 3) or n in exceptions.get(k, ()))


def verify_table(path, exhaustive):
    coverage = Counter()
    seen = set()
    cyclic = tiny = wins = 0
    maxima = {}
    with path.open() as f:
        for row in csv.DictReader(f):
            n = int(row["N"])
            factors = tuple(map(int, row["group"].split("x")))
            assert n == prod(factors) and all(m >= 2 for m in factors)
            assert all(b % a == 0 for a, b in zip(factors, factors[1:]))
            assert (n, factors) not in seen
            seen.add((n, factors))
            coverage[n] += 1

            vertices = [x[::-1] for x in product(*(range(m) for m in factors[::-1]))]
            marks = [int(x) for x in row["marks"].split()]
            assert len(set(marks)) == int(row["size"]) == len(marks)
            assert all(0 <= x < n for x in marks)
            s = {vertices[x] for x in marks}

            def add(x, y):
                return tuple((a+b) % m for a, b, m in zip(x, y, factors))

            sums = {add(x, y) for x, y in combinations_with_replacement(s, 2)}
            assert len(sums) == len(s)*(len(s)+1)//2
            differences = n-prod(2 if m % 2 == 0 else 1 for m in factors)
            upper = (1+isqrt(1+4*differences))//2
            assert len(s) <= upper == int(row["upper"])

            pairs = set()
            degree = n
            index = {v: i for i, v in enumerate(vertices)}
            for i, x in enumerate(vertices):
                neighbors = sorted(index[tuple((a-b) % m for a, b, m in zip(y, x, factors))]
                                   for y in s if y != add(x, x))
                assert all(i != j and add(x, vertices[j]) in s for j in neighbors)
                degree = min(degree, len(neighbors))
                for pair in combinations(neighbors, 2):
                    assert pair not in pairs, (n, factors, pair)
                    pairs.add(pair)
            assert degree == int(row["degree"])
            maxima[n] = max(maxima.get(n, 0), degree)
            if exhaustive:
                assert row["status"] == "exact"
                if len(factors) == 1:
                    assert len(s) == published_cyclic_size(n)
                    cyclic += 1
                if n <= 16:
                    largest = highest = 0
                    for k in range(1, upper+1):
                        for sub in combinations(vertices, k):
                            if len({add(x, y) for x, y in combinations_with_replacement(sub, 2)}) != k*(k+1)//2:
                                continue
                            largest = max(largest, k)
                            highest = max(highest, k-any(add(x, x) in sub for x in vertices))
                    assert (largest, highest) == (len(s), degree)
                    tiny += 1
            else:
                assert factors in ((n,), (isqrt(n), isqrt(n)))
    if exhaustive:
        assert sorted(coverage) == list(range(5, max(coverage)+1))
        assert all(k == group_count(n) for n, k in coverage.items())
        print(f"Verified {len(seen)} witnesses across all abelian group types of orders 5–{max(coverage)}.")
        print(f"Matched {cyclic} cyclic maxima to Buratti–Stinson and {tiny} small cases to direct brute force.")
    else:
        assert coverage == {n: 2 for n in (196, 225, 576, 1156, 1225, 1296)}
        with path.with_name("gap-results.csv").open() as f:
            for row in csv.DictReader(f):
                wins += maxima[int(row["N"])] > int(row["baseline_delta"])
        print(f"Verified {len(seen)} gap-order sum graphs; {wins} orders exceed the recorded deletion baseline.")


if __name__ == "__main__":
    directory = Path(__file__).parent
    verify_table(directory/"sidon-small.csv", exhaustive=True)
    verify_table(directory/"sidon-gap.csv", exhaustive=False)
