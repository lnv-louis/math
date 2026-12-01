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

## A394410: limits of algebraic factorization and factor tables

- **Standard Aurifeuillian split.** [Brent's identity](https://maths-people.anu.edu.au/~brent/pd/rpb135.pdf)
  gives a difference of squares at `p` for `Φ_p(p)` when
  `p ≡ 1 (mod 4)`, not for the target `Φ_(2p)(p) = Φ_p(−p)`.
  In fact `Φ_(2p)(pX²)` is irreducible over the rationals in this
  case. For a primitive `2p)-th root `ζ`, the field
  `K = ℚ(ζ) = ℚ(ζ_p)` contains `√p` by the quadratic Gauss sum,
  but no square root of `ζ): any such root would be primitive of
  order `4p` and have degree `2(p−1)`, twice the degree of `K`.
  Thus `ζ/p` is not a square in `K`. A root `α` of
  `Φ_(2p)(pX²)` with `pα² = ζ` generates an extension of
  degree `2[K:ℚ]` since `ℚ(α)` contains `K`. This equals the
  degree of the polynomial. The target base is `1 mod 4`.
- **Sum-of-two-squares substitution.** The recurrence gives a
  bivariate specialization, but the polynomial
  `Φ_(2p)((X²+Y²)/2)` does not factor over the rationals either.
  Over the algebraic closure, put `U = X+iY` and `V = X−iY`.
  The factors are, up to constants, `UV−2ζ` over the primitive
  `2p`-th roots `ζ`. Each is irreducible (linear in `U` and
  primitive over the polynomial ring in `V)). In the original
  coordinates, Galois acts transitively on those factors, so no
  proper product is rational. Neither polynomial irreducibility
  result implies primality after specialization.
- **Published tables.** The [Cunningham tables](https://homes.cerias.purdue.edu/~ssw/cun/intro.txt)
  cover bases 2, 3, 5, 6, 7, 10, 11 and 12, not this base.
  Switching to the reciprocal base `c` only changes the base;
  the exponent stays the 62-digit `p`. [OEIS A056826](https://oeis.org/A056826)
  records the conjecture, not a factor or a certificate for
  this quotient.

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
representatives. There is no primitive character of conductor 10:
the relevant odd characters modulo 10 are induced from conductor 5.
Their missing Euler factor at 2 supplies the parity test after
subtracting half the mod-5 sum. Parity alone also fails: `p = 2161`
has index 72 and satisfies the parity condition but not the mod-5
condition. These are the only separate successes below `10^7`
with index at least three.

Both conditions are sums over the nontrivial quotient characters
(sums of Galois traces over orbits fixing `i`), and each can vanish
despite individual odd special values being nonzero. At index three
the two equations isolate both characters if `2 ∉ ⟨10⟩`.
If `2 ∈ ⟨10⟩`, the weighted equation is a scalar multiple of the
unweighted one. In general at index greater than three, two equations do
not determine all the individual values. They can still isolate one at
index four when the class of `2` has order two.
See the [index-three result](RESULTS.md#a073761-index-three-when-2-is-outside-the-subgroup).

## A073761: doubling, quintupling, and the missing relation

The total parity count is automatic: `10 ∣ d` forces `−1 ∈ H`,
so `r ↦ p−r` pairs even and odd representatives.
For example, `p = 251` has `d = 50` and `2 ∈ H`,
with 25 even representatives but mod-5 counts `(13,13,8,8,8)`.
The [doubling identity](RESULTS.md#a073761-when-2-is-a-power-of-10)
explains why the finer parity test adds nothing to mod-5 uniformity
in this subcase.

Since `5 = 10/2 ∈ H` as well, multiplication by 5 rewrites the
mod-5 residue counts as the counts in fifths of the interval `[0,p)`:
the new representative is `5r−p⌊5r/p⌋ ≡ −⌊5r/p⌋ mod 5`.
This is the same test in new coordinates, not another constraint.
Weighting the existing special values by `χ(5)` would give the
same sum, because `χ(5) = χ(2) = 1` on the quotient characters;
there is also no missing Euler factor at 5 to remove from a character
already of conductor `5p`. No independent relation is obtained.
