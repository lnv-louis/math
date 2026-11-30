# Left to Solve: bounded counterexample sweep

No counterexample was found. The numerical searches cover only their finite
ranges, and the graph search covers only the graphs sampled. None is a Lean proof.

## OEIS A182126: most frequent consecutive-prime remainder

[Left to Solve](https://lefttosolve.com/p/OeisA182126.conjecture1) · [OEIS](https://oeis.org/A182126)

For one-based primes `p_n`, let `a(n) = (p_n * p_(n+1)) mod p_(n+2)`.
The conjecture says that **every** mode of `a(1), …, a(x)` is divisible by
120 for every `x > 10^9`. A tie with a nonmultiple would refute the Lean statement.

An odd-only segmented Eratosthenes sieve generates consecutive primes. For
each triple `p, q, r` the code computes `((r - p) * (r - q)) mod r`
exactly, without assuming the gap product is smaller than `r`. It updates the
two class maxima (multiples and nonmultiples of 120) after every term. A
maximum in the nonmultiple class at least as large as the multiple maximum
is precisely the condition sought.

**Result:** no counterexample at any prefix `1,000,000,001 ≤ x ≤
2,000,000,000` (114.86 s). The smallest lead of the best multiple over the
best nonmultiple was 1,777,373 occurrences at `x = 1,000,000,416`. At the
last prefix, 120 occurred 33,043,316 times and the leading nonmultiple, 96,
occurred 29,560,843 times. The last prime used was 47,055,833,533.

## OEIS A053000: primes just above squares

[Left to Solve](https://lefttosolve.com/p/OeisA53000.conjecture) · [OEIS](https://oeis.org/A053000)

The conjecture says that for every `n > 0`, the least prime strictly greater
than `n²` is at most `n² + 1 + φ(n)`. The totient sieve computes the bound
exactly; the search scans offsets in order using [the seven deterministic
Miller–Rabin bases for unsigned 64-bit integers](https://miller-rabin.appspot.com/).
All tested integers fit in that range.

**Result:** no counterexample for `1 ≤ n ≤ 10,000,000` (43.28 s).
The tightest case among `n > 1` was `n = 12`: least prime 149, offset 5,
bound 5. The Left to Solve brief reports an earlier search through 1,000,000.

## Erdős #628: Tihany splitting at (4, 4)

[Left to Solve](https://lefttosolve.com/p/Erdos628.erdos_628) · [Erdős Problems](https://www.erdosproblems.com/628)

In the `k = 7, a = b = 4` case, a counterexample is a graph with chromatic
number 7, no 7-clique, and no partition whose two induced subgraphs each
have chromatic number at least 4.

The sampler generates each labeled graph by drawing a pseudorandom value
for each edge and comparing its residue modulo 100 with the stated edge
percentage. A clique search and exact DSATUR backtracking filter for the
hypotheses. For each eligible graph it first tests up to 128 pseudorandom
partitions, then, if needed, enumerates all partitions up to swapping the
sides. A split is valid exactly when both sides fail the 3-colorability test.

**Result:** 400,000 samples; 75,418 passed the hypotheses and all had a
verified split among the first 128 attempts. The exhaustive fallback was
not needed. This is not an enumeration of graphs of these sizes.

| Vertices | Edge percentage | Seed | Samples | Eligible | Seconds |
|---:|---:|---:|---:|---:|---:|
| 16 | 66 | 62816 | 100,000 | 12,051 | 0.39 |
| 20 | 56 | 62820 | 100,000 | 16,675 | 0.71 |
| 24 | 50 | 62824 | 100,000 | 22,409 | 1.21 |
| 28 | 45 | 62828 | 100,000 | 24,283 | 2.99 |

## Reproduce

Commands run from this directory with GCC 11.4.0. Timings are per process on
a Linux VM; some searches ran concurrently.

```sh
for name in prime_modes square_intervals tihany; do
  g++ -std=c++20 -O3 -Wall -Wextra "$name.cpp" -o "/tmp/$name"
  "/tmp/$name" --self-test
done
/tmp/prime_modes 1000000001 2000000000 50000000000
/tmp/square_intervals 10000000
/tmp/tihany 16 66 100000 62816
/tmp/tihany 20 56 100000 62820
/tmp/tihany 24 50 100000 62824
/tmp/tihany 28 45 100000 62828
```
