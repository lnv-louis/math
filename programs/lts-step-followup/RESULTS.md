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

# A073761: index three when 2 is outside the subgroup

Let `p` be prime, coprime to 10, and `10 ∣ d = ord_p(10)`. Put
`H = ⟨10⟩` and `m = (p−1)/d`. **If `m = 3` and `2 ∉ H`, the
decimal period is not equidistributed.** The criterion below uses
parity in addition to the mod-5 information used at index two.
It also excludes index four when `2 ∉ H` but `4 ∈ H`.

## Five counts and two character sums

Let `N_a` count the representatives of `H` congruent to `a mod 10`.
Since `d` is even, `−1 ∈ H`. Reflection `h ↦ p−h` sends class
`a` to `1−a mod 10`. Thus the counts in classes
`(0,1), (2,9), (3,8), (4,7), (5,6)` are paired. Write
`(A,B,C,D,E) = (N_0,N_2,N_3,N_4,N_5)`, and put
`(a,b,c) = (A+E,B+D,2C)`. The mod-5 counts are `(a,a,b,c,b)`.
Equidistribution holds exactly when both conditions hold:

- **Mod 5:** `a = b = c = d/5`.
- **Parity:** `A = E` and `B = D`.

Fix the odd character `ψ mod 5` with `ψ(2) = i`. Let `X` consist
of the nontrivial characters modulo `p` trivial on `H`. They are all
even and primitive. For `χ ∈ X`, write `Lχ = L(0,χψ)`; all sums below
run over `X`, with equal weight unless indicated. The exact identities are

```text
Σ Lχ                      = −m/5 · [(-6−2i)a + (4−2i)b + (2+4i)c]
Σ (1/2 − χψ(2)) Lχ         = −m · [(-1+i)(A−E) + i(B−D)]
```

The first sum vanishes exactly in the mod-5 case: its imaginary part
gives `2c = a+b` and its real part then gives `a=b`; the total
`2a+2b+c = d` fixes their common value. The second
vanishes exactly in the parity case. Another parity test uses
`θ = χψ` and character sums on the lower half of the residues:

```text
Σχ [2θ(2) Σ_{1 ≤ k < p/2} θ(k) − Σ_{1 ≤ r < p} θ(r)]
  = m · [(E−A) + (1+i)(B−D)].
```

Indeed, each bracket weights the even representatives by `+1` and the
odd representatives by `−1`; the unrestricted range has equally many
of each parity in every mod-5 class. Orthogonality
`Σχ χ(r) = m·1_H(r) − 1` gives the stated signed sum.

For the weighted identities, let `ψ₅ = ψ` and let `ψ₁₀` be its
induction to modulus 10, zero on even integers. For `N = 5, 10` define
`F_N(t) = Σ_{j=0}^{N−1} j ψ_N(t+j)`. Group the weighted-sum formula
for `L(0, χψ_N)` modulo `p). Since `p ≡ 1 mod N` and
`Σ_{j=0}^{N−1} ψ_N(t+j)=0`, this gives
`L(0, χψ_N) = −(1/N) Σ_{r=1}^{p−1} χ(r) F_N(r)`.
The `F_N` have mean zero over a period, so orthogonality leaves only
the contribution from `H` when summing over `χ`.
The values of `F_5` on the mod-5 pairs `{0,1}, {2,4}, {3}` are
`−3−i, 2−i, 2+4i`, respectively, giving the first formula.
Removing the Euler factor at 2 gives
`L(0, χψ₁₀) = (1−χψ(2)) Lχ`, so the second formula uses the
weight `F₁₀/10 − F₅/10`. In the five reflection pairs listed
above, its respective values are `(-1+i)/2, i/2, 0, −i/2, (1−i)/2`.

## Index-three and index-four subcases

Equidistribution would force both `Σ Lχ = 0` and
`Σ χ(2) Lχ = 0`, since `ψ(2) = i ≠ 0`. At index three the
two characters are `χ` and `χ²`. If `2 ∉ H`, the two values
`χ(2)` and `χ²(2)` are the distinct nontrivial cube roots of
unity. The two equations force `Lχ = Lχ² = 0` (here `Lχ²`
denotes `L(0,χ²ψ)`). But `χψ` is primitive and odd, so
`Lχ ≠ 0` by the same functional equation and nonvanishing at 1
used above. If `2 ∈ H`, the two equations are dependent:
mod-5 uniformity and the parity condition are then equivalent, not
contradictory. The argument does not exclude that subcase or settle H2.

At index four, suppose the class of `2` has order two, so `2 ∉ H`
but `4 ∈ H`. If `χ` generates the quotient character group,
`χ(2) = χ³(2) = −1` and `χ²(2) = 1`. Adding the two equations
isolates `2L(0,χ²ψ) = 0`, again contradicting nonvanishing for a
primitive odd character. For example, `p = 2521` lies in this
subcase (`d = 630`, `2^d ≡ −1 mod p`).

## Lean and computation

[A073761Reflection.lean](A073761Reflection.lean) reuses
`equi_iff_rem` and checks that `p−h` stays in the period
remainders (`sub_mem_periodRemainders`), the paired counts coincide
(`residueCount_reflection`), and `Equi` is equivalent to the
five-count criterion (`equi_iff_five_counts`). The character
identities and index-three argument are on paper, not formalized.
From the repository root, using the same Lean and Mathlib as above:

```sh
proofs="$PWD/programs/lts-step-followup"
build_dir="$(mktemp -d)"
cd /path/to/formal-conjectures
lake env lean -R "$proofs" -DwarningAsError=true -o "$build_dir/A073761Residues.olean" "$proofs/A073761Residues.lean"
LEAN_PATH="$build_dir" lake env lean -DwarningAsError=true "$proofs/A073761Reflection.lean"
```

Among the 32,657 primes below `10^7` with `10 ∣ d` and
`m ≥ 3`, 3 satisfy only the mod-5 condition, 1 satisfies only the
parity condition, 0 satisfy both, and 32,653 satisfy neither.
The mod-5-only examples are `p = 24091, 311881, 3471301`
at indices `11, 6, 24795`, respectively. The parity-only example
is `p = 2161`, `d = 30`, `m = 72`, with five counts
`(4,1,5,1,4)`.
Of the 9,363 index-three candidates, 6,238 have `2 ∉ H` and
3,125 have `2 ∈ H`. The numeric check evaluates the weighted
sums directly at five sample primes, including examples satisfying
each condition separately.

```sh
gcc -O3 -march=native -fopenmp -o search_a073761 programs/lts-step-followup/search_a073761.c -lm
./search_a073761 2 10000000 3 1000000000 parts
python3 programs/lts-step-followup/check_a073761_characters.py
```

# A073761: when 2 is a power of 10

Let `p` be prime and coprime to 10, with `10 ∣ d = ord_p(10)`, and
suppose `2 ∈ H = ⟨10⟩`. Then **uniformity modulo 5 of the
representatives of `H` is equivalent to equidistribution of the
decimal period.** This has an elementary proof that does not use
character sums.

Doubling permutes `H`. For `1 ≤ r < p` with `r ≡ a mod 5`, the
representative of `2r` is either the even number `2r` or the odd
number `2r−p`. Since `p ≡ 1 mod 10`, these two cases have classes
`2a` and `2a−1` modulo 10. Conversely, those classes determine the
parity of the doubled representative, and hence the class of `r` modulo
5. Writing `M_a` for the count modulo 5 and `N_a` for the count modulo
10, we get

```text
M_a = N_a + N_{a+5} = N_{2a} + N_{2a−1}    (indices modulo 10)
```

With the five reflection counts `(A,B,C,D,E)` above, taking
`a = 0, 2` gives `E = B = C`. Thus either mod-5 uniformity or the
five-count parity condition forces all five counts to coincide.
The Lean file [A073761Reflection.lean](A073761Reflection.lean)
proves the count identity (`modFive_count_eq_double`) and the
equivalence (`equi_iff_modFive_of_two_mem`). Use the same Lean commands
as above. Neither theorem asserts that uniformity modulo 5 is
impossible.

## Reproducing the restricted census

The census checks primes with `10 ∣ d`, `m = (p−1)/d ≥ 3`, and
`2 ∈ H`. It sieves primes, determines the exact order by factorizing
`p−1`, and tests `2^d ≡ 1 mod p`: the `d` elements of `H` are
already all the roots of `X^d−1` in the field. The test uses the
first half of the decimal period because the other half has complementary
digits. It records two counts in that half, for digit sets
`{0,4,5,9}` and `{1,3,6,8}`. These sets are invariant under
`j ↦ 9−j`; using `j ≡ −r' mod 10` their half-period counts
are exactly `A+E` and `B+D`. Both must equal `d/5` for the period
to be equidistributed; the remaining mod-5 count is then `d/5`
by the total.

[The search](search_a073761.c) advances nine digits at a time by exact
integer division of `10^9 r` by `p` (a fixed-point reciprocal plus
one correction). It emits `p d first second` in ascending prime order,
so each row with a count different from `d/5` is a failure witness.
The SHA-256 digest fingerprints the complete output for each half-open
range, regardless of OpenMP scheduling. This is a reproducible
computational certificate, not a Lean-verified finite proof.

In total, **none of the 150,142 candidates below `2 × 10^8`** passed
both counts. The bound applies only to the `2 ∈ H` subcase.

| Range | Primes | `10 ∣ d` | Checked | Survivors | SHA-256 of witness rows |
| --- | ---: | ---: | ---: | ---: | --- |
| `[2, 10^7)` | 664,579 | 98,184 | 9,033 | 0 | `7c92b34035d33ad3dc6c96e2df22afbdf00217f178901a5764cf1e298325784c` |
| `[10^7, 10^8)` | 5,096,876 | 752,030 | 69,009 | 0 | `f840ef13bf1c23937f2ef0536bf1d292f20f26e6d31206a10723b5ecd3652d21` |
| `[10^8, 2 × 10^8)` | 5,317,482 | 785,835 | 72,100 | 0 | `4f6e7d8594dcec8197b3a0c77e1593df9306f3341a1eb6923be299bf7f3bd369` |

```sh
gcc -std=c11 -O3 -march=native -fopenmp -Wall -Wextra -Werror \
    -o search_a073761 programs/lts-step-followup/search_a073761.c -lm
for bounds in '2 10000000' '10000000 100000000' '100000000 200000000'; do
    set -- $bounds
    OMP_NUM_THREADS=4 ./search_a073761 "$1" "$2" 3 1000000000 two-in-certificate > "witnesses-$2.tsv" || exit
    sha256sum "witnesses-$2.tsv"
done
python3 -m unittest discover -s programs/lts-step-followup -p 'test_*.py'
```

The unit test uses independent trial division and full, one-digit long
division to check every row below 20,000. The three runs above took
about 5.5 minutes in total on four threads.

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
