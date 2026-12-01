# Graveyard

## A394410: cyclotomic factor search

[OEIS A394410](https://oeis.org/A394410) ·
[OEIS A056826](https://oeis.org/A056826) ·
[Left to Solve H1](https://lefttosolve.com/p/oeis-a394410.R1.H1)

The target is the primality of `Q = (p^p + 1)/(p+1) = Φ_(2p)(p)`,
where the reduction certifies

```text
p = 10432944231518126190458416657023933731548823182242327927044209
```

as prime. If a prime `q` divides `Q`, it is odd and does not divide
`p+1`: substituting `p ≡ −1 (mod q)` in the alternating geometric sum
would give `Q ≡ p (mod q)`, not zero. Thus `p` has order `2p`
modulo `q`, so `q = 2kp+1`. The segmented sieve strikes this progression
at primes up to 200,000. No eligible prime `q` is struck: even the
first candidate exceeds the sieve cutoff. Each survivor is tested for
`p^p ≡ −1 (mod q)` using `gmpy2.powmod`. A hit, even if composite,
is checked modulo `q(p+1)` to confirm it divides the quotient rather
than just the numerator.

The second phase also used a quadratic reciprocity filter. Here
`p ≡ 1 (mod 4)` and `q ≡ 1 (mod p)`, so for prime `q) the Legendre
symbol `(p/q) = (q/p) = 1`. Euler's criterion then gives
`1 ≡ p^((q−1)/2) = (p^p)^k ≡ (−1)^k (mod q)`, so `k` must be even.
This halves the index range without excluding any prime factor.

Neither phase found a factor. The first tested 183,138,768 survivors
for `1,000,001 ≤ k ≤ 1,992,000,000`. The reciprocity-filtered phase
tested 283,753,973 survivors in the contiguous range
`1,992,000,001 ≤ k ≤ 8,162,000,000`. Total worker CPU time was about
3,600 seconds (eight workers, gmpy2 2.3.2 / GMP 6.3.0).
Some blocks above the contiguous endpoint were also tested but are
not included in the bound.

Reproduce the two contiguous phases with Python 3 and `gmpy2`.
The explicit endpoints make the search independent of wall-clock time;
increase the CPU budget on a slower machine if necessary.

```bash
python3 programs/lts-step-followup/search_a394410.py --all-k --end 1992000000 --cpu-seconds 36000
python3 programs/lts-step-followup/search_a394410.py --start 1992000001 --end 8162000000 --cpu-seconds 36000
```

The original PR #30 configuration was reproduced with
`--all-k --start 1 --end 1000000 --sieve-limit 2000 --workers 1 --cpu-seconds 30`:
147,430 survivors tested, no factor. The combined result bounds **prime
factors in this progression only**, not primality. The input prime has
62 digits, but the quotient has about `6.37 × 10^62` digits
(`log₁₀ Q ≈ p log₁₀ p`). Materializing it, let alone performing an
ordinary primality test or verifying a certificate whose arithmetic
uses that modulus, is infeasible. No exact settlement appeared in a
preliminary OEIS, arXiv, or Palomar search. A factor would refute the
hypothesis; the current step checker accepts `OMA.solution`, not a
step disproof.

## A073761: nonvanishing is not a higher-index proof

The [index-two argument](RESULTS.md) isolates a single quadratic
character. At larger index, the same use of the indicator of
`⟨10⟩` gives only an aggregate identity. The earlier search in
[PR #30](https://github.com/lnv-louis/math/pull/30) found no
equidistributed proper period for primes up to 200,000. Neither the
bounded computation nor individual character nonvanishing settles the
higher-index case.

## A073761: uniformity modulo five is not enough

The index-two proof uses only that `⟨10⟩` is uniform modulo 5.
That information cannot settle higher index. Below `10^7`, exactly
three nonprimitive candidates have `⟨10⟩` uniform modulo 5:

| `p` | `d` | Index | Counts of `r mod 10`, `r ∈ ⟨10⟩`, for residues 0–9 |
| ---: | ---: | ---: | --- |
| 24,091 | 2,190 | 11 | 220, 220, 223, 219, 215, 218, 218, 215, 219, 223 |
| 311,881 | 51,980 | 6 | 5211, 5211, 5221, 5198, 5175, 5185, 5185, 5175, 5198, 5221 |
| 3,471,301 | 140 | 24,795 | 21, 21, 11, 14, 17, 7, 7, 17, 14, 11 |

Each fails equidistribution only modulo 10, through the parity of the
representatives. A higher-index proof must use that parity, for
example characters of conductor 10 or the position of `r` in `[1, p−1]`.
