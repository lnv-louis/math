# A073761: the proper period cannot have index two

[OEIS A073761](https://oeis.org/A073761) ·
[Left to Solve H2](https://lefttosolve.com/p/oeis-a073761.R1.H2) ·
[Lean definitions and reduction](https://github.com/lefttosolve2/open-math-agents/pull/103671)

Let `p` be prime and coprime to 10. Write `d = ord_p(10)`, with `10 | d`.
If the digits in the period of `1/p` are equally frequent, then
`d ≠ (p−1)/2`.

## Proof

Let `H = ⟨10⟩ ⊆ (ℤ/pℤ)×`, with representatives in `[1,p−1]`.
Since `d | p−1`, we have `p ≡ 1 (mod 10)`. Each long-division step
has the form `10r = pb + r′`, where `b` is the digit. Therefore
`b ≡ −r′ (mod 10)`. The next remainders `r′` run through `H`
once per period, so uniform digits make the representatives of `H`
uniform modulo 10 and hence modulo 5.

Suppose `d = (p−1)/2`. Then `H` is the quadratic-residue subgroup,
and its quadratic character `χ` is even: the subgroup has even order
and contains `−1`. The whole range `[1,p−1]` is uniform modulo 5,
as is its subset `H`. On each residue class modulo 5 the sum of
`χ(r) = 2·1_H(r) − 1` over that range is therefore zero.

Take an odd primitive Dirichlet character `ψ` modulo 5, for example
`ψ(2) = i`. The product `θ = χψ` is primitive modulo `5p`
(the conductors are coprime) and is odd. Consider the sum

$$
S = \sum_{n=0}^{5p-1} n\theta(n)
  = \sum_{r=1}^{p-1}\chi(r)\sum_{j=0}^4(r+jp)\psi(r+jp).
$$

In the inner sum the term multiplied by `r` vanishes, since
`r+jp` runs through all residues modulo 5 and `ψ` is nonprincipal.
The rest, `p∑ⱼ j ψ(r+jp)`, depends only on `r mod 5`. The five
vanishing quadratic character sums give `S = 0`. But
`L(0,θ) = −S/(5p)`, and the functional equation for the primitive odd
character `θ` relates this value by a nonzero factor to
`L(1,conj θ) ≠ 0`. This contradiction excludes index two.
The special-value formula follows from the
[Hurwitz zeta decomposition](https://dlmf.nist.gov/25.15.E3) and
[the value at zero](https://dlmf.nist.gov/25.11.E13); see also the
[primitive functional equation](https://dlmf.nist.gov/25.15.E5).

## What this does not prove

At index larger than two, uniformity of the subgroup does not give
vanishing sums for an individual nontrivial character on the quotient
group. Expanding the subgroup indicator yields a sum over several
characters; individual nonvanishing does not preclude cancellation.
This argument leaves every higher index open.

The exact Lean target requires `per p = p − 1` under the primality,
coprimality, divisibility, and `Equi p` hypotheses. It admits a reduction
into two independent hypotheses under those same assumptions:
`2 * per p ≠ p − 1` and
`2 * per p ≠ p − 1 → per p = p − 1` (equivalently, the conclusion
in the case outside index two). Applying the latter to the former
proves the original target. The first is the case proved here on paper;
the second is unproved.

The pinned Mathlib has `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`,
`DirichletCharacter.LFunction_eq_completed_div_gammaFactor`, and
`DirichletCharacter.LFunction_apply_one_ne_zero`. They provide a route
to the needed nonvanishing at zero, not a ready-made lemma. Mathlib's
`HurwitzZetaValues.lean` explicitly omits the needed value at zero
(its Bernoulli formula requires a strictly negative integer).
No ready-made generalized Bernoulli or weighted character-sum bridge
was found. The index-two proof is feasible in principle, not a short
formalization with the current library.

# A073761: no counterexample below 10^8

For every prime `p < 10^8` with `10 | d = ord_p(10)` and index
`m = (p−1)/d ≥ 3`, the digits of the period of `1/p` are not
equidistributed. With the index-two theorem above, every prime
`p < 10^8` satisfies the exact H2 implication. This extends the
earlier bound of 200,000 from [PR #30](https://github.com/lnv-louis/math/pull/30).

| Range | Primes | `10 ∣ d` | Index 1 | Index 2 | Index ≥ 3 checked | Counterexamples |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `[2, 10^7)` | 664,579 | 98,184 | 52,430 | 13,097 | 32,657 | 0 |
| `[10^7, 10^8)` | 5,096,876 | 752,030 | 401,352 | 100,240 | 250,438 | 0 |
| `[2, 10^8)` | 5,761,455 | 850,214 | 453,782 | 113,337 | 283,095 | 0 |

The program [search_a073761.c](search_a073761.c) computes `d` from the
factorization of `p−1`, then counts the digits `⌊10r/p⌋` over
`r ∈ ⟨10⟩`. It uses `r ↦ p−r`, which maps digit `j` to `9−j`, to scan
half the period. On `[2, 100000)` with index 1 included, it lists
exactly the 750 primes of the [A073761 b-file](https://oeis.org/A073761/b073761.txt)
below 100,000. A separate run of index 2 on `[2, 10^7)` found no
equidistributed period, as the theorem predicts.

```sh
gcc -O3 -march=native -fopenmp -o search_a073761 programs/lts-step-followup/search_a073761.c -lm
./search_a073761 2 100000 1 1000000 list   # validation against OEIS
./search_a073761 2 10000000 3 1000000000   # arguments: lo hi min_index max_index
```

## Lean: digits as remainders modulo ten

[A073761Residues.lean](A073761Residues.lean) copies the Left to Solve
definitions `per` and `Equi` and proves, with no `sorry`:

- `mod_ten_of_dvd_per`: a prime coprime to 10 with `10 ∣ per p` has `p % 10 = 1`.
- `equi_iff_rem`: if `p % 10 = 1`, then `Equi p` holds exactly when the
  remainders `10^k % p`, `1 ≤ k ≤ per p`, are equidistributed modulo ten.
- `equi_iff_scaled_rem`: `Equi p` is equidistribution of `⌊10 (10^k % p) / p⌋`
  over `0 ≤ k < per p`, the form the search counts.

These lemmas make the first step of the index-two proof formal. The
character-sum step is not formalized.

```sh
proof="$PWD/programs/lts-step-followup/A073761Residues.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

Tested with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

# A394410: odd-square multipliers are impossible

Let `p = a(10)` be the [62-digit prime](GRAVEYARD.md#a394410-cyclotomic-factor-search)
and `Q = (p^p + 1)/(p+1) = Φ_(2p)(p)`. The known progression and
quadratic-reciprocity test require each prime factor to have the form
`q = 2kp + 1` with `k` even. In addition, **`k` cannot equal
`2s²` for any odd `s`**, at any size.

For any odd `p` and any `q = cp+1`, the identity `cp ≡ −1 (mod q)`
gives `q | p^p + 1` exactly when `c^p ≡ 1 (mod q)`. If `q` is
prime and greater than `p+1`, this also tests divisibility of `Q`
exactly. When `c = 4s²`, a hit would give `(2s)^(2p) ≡ 1 (mod q)`.
Since `(q−1)/2 = 2ps²`, Euler's criterion would make `2s` a square
modulo `q`. But `q ≡ 5 (mod 8)` makes `2` a nonsquare, and Jacobi
reciprocity gives `(s/q) = (q/s) = (1/s) = 1`: `q ≡ 1 (mod 4)`
and `q ≡ 1 (mod s)`. This contradiction proves the exclusion.

[A394410Factors.lean](A394410Factors.lean) checks the equivalences and
exclusion for every odd base, without assuming the base is prime.
It also checks the limit of the result: for `p = 137 ≡ 1 (mod 8)`,
`q = 136453 = 4·249·137+1` is a prime divisor of `Q`. Thus one
cannot exclude all odd multiples of `4p` in `q−1` by the base
congruence alone. The odd-square exclusion is sparse: it covers
31,941 values of `k` in the previous search range, whether or not
their corresponding `q` is prime. It does not extend the contiguous
bound or determine whether the target `Q` is prime.

```sh
proof="$PWD/programs/lts-step-followup/A394410Factors.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

The toolchain and Mathlib revision are the same as above. The theorems
use only `propext`, `Classical.choice`, and `Quot.sound`.
