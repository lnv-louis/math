# Sunflower program results

## S1 — The three-petal spread constant must be at least four

In [Left to Solve's spread step](https://lefttosolve.com/api/problems/Erdos20.erdos_20.R2.H2),
set the petal count to three. A width-nine family of 20,000 sets is strictly
3-spread and 3-sunflower-free. This excludes integer thresholds 1, 2 and 3
for that step; 4 is the first integer not excluded by this witness, not a
proved sufficient threshold.

### Product rule

For a nonempty `b`-uniform family `F` of size `s`, with `b > 0`, write
`d_F(T)` for the number of members containing `T`. Its spread threshold
`σ(F)` is the minimum of `s^(1/b)` and all `(s/d_F(T))^(1/|T|)` with
`T ≠ ∅` and `d_F(T) > 0`. The size term already occurs for any member
`T ∈ F`, since uniformity gives `d_F(T) = 1`. For `0 < r < σ(F)`,
both strict inequalities of the Left to Solve hypothesis hold.

The disjoint-block product of `t ≥ 1` copies of `F` is `bt`-uniform
of size `s^t`, since restricting to blocks recovers every tuple of
members. If three product members have equal pairwise intersections,
their restrictions in each block do too. A block cannot have exactly two
equal restrictions: equality of pairwise intersections then says the
repeated restriction is contained in the third, and equal sizes force
equality. If `F` is 3-sunflower-free, three distinct restrictions are
also impossible. Thus all restrictions are equal in every block, so the
three product members were not distinct.

For a trace `T` write `T_i` for its restriction to block `i`. A trace
using a point outside the blocks has codegree zero. Otherwise the product
codegree is `∏_i d_F(T_i)`, with `d_F(∅) = s`. Thus
`r^|T| d_product(T)/s^t = ∏_i (r^|T_i| d_F(T_i)/s)`: empty blocks
contribute 1, and at least one nonempty block contributes strictly less
than 1 for every nonempty trace. The size inequality also multiplies.
Conversely a minimizing trace in one block alone attains the seed
threshold, so repeated products preserve `σ); they do not increase it.

### Finite results

| Width | Scope or construction | Members | Spread threshold |
| --- | --- | ---: | ---: |
| 1 | Two singletons | 2 | 2 |
| 2 | Two disjoint triangles | 6 | √6 ≈ 2.449490 |
| 3 | Exhaustive on at most seven points | 11 | 11/5 = 2.2 |
| 3 | Two disjoint projective-plane seeds | 20 | 20^(1/3) ≈ 2.714418 |
| 4 | Doubled Abbott–Hanson construction | 54 | 54^(1/4) ≈ 2.710806 |
| 9 | Two disjoint copies of the self-substituted projective-plane seed | 20,000 | 20000^(1/9) ≈ 3.005330 |

The size bounds 2, 6 and 20 give the global spread optima at widths 1–3
because the corresponding witnesses attain the size term. The width-four
row is a candidate, not a global optimum. Its 27-member seed takes two
points from each of two of three disjoint three-point blocks, as in
[Axante et al., Eq. (6.14)](https://arxiv.org/html/2609.06175#S6.E14).

The [search](search_spread.py) exhausts width 1–3 families on a labeled
seven-point universe, allowing unused points. It fixes the first edge by
relabeling and removes precisely the extensions that would complete a
forbidden triple. It only prunes when the upper bound on final family size
and the current lower bounds on its maximum codegrees preclude any
better score. The size caps are 2 and 6 at widths 1 and 2; at width 3,
each point-link is itself a 3-sunflower-free width-two family, so the sum
of point degrees is at most 6 times the ground-set size.
The comparisons raise all ratios to a common integer power and use
exact fractions. The script prints the maximizing witnesses, computes the
larger constructions' codegrees directly, and checks sunflower-freeness
by enumerating triples except at width nine, where the proof below applies.

### The width-nine witness

Let `H` be the intersecting 3-uniform ten-triangle triangulation of the
projective plane: take `{i,i+1,∞}` and `{i,i+1,i+3}` for every
`i ∈ ℤ/5`. It has no 3-sunflower and maximum codegrees 5, 2 and 1
at trace sizes 1, 2 and 3, respectively. These are finite checks in
[Spread.lean](Spread.lean).

Use the same seed as both the outer and inner family in an intersecting
substitution (the [classical construction](https://mathoverflow.net/questions/163689/what-is-the-best-lower-bound-for-3-sunflowers)).
Use six disjoint blocks, one per outer point. For each outer triple in
`H`, choose an inner triple independently from a copy of `H` in each
of the three indicated blocks. The resulting family has `10 · 10^3`
distinct members of size 9. Any two outer triples meet, and in a common
block the inner triples meet, so the substituted family is intersecting.
Moreover the blocks hit by a pairwise intersection are exactly the
intersection of the two outer triples. Thus a sunflower would give
three outer triples with equal pairwise intersections. As in the product
proof, they must all agree, and then all three inner triples must agree
in each occupied block. Now take two disjoint copies of the entire
substituted family. A mixed triple cannot be a sunflower: the two members
in one copy meet, but pairs crossing the copies are disjoint. Thus this
20,000-member family `G` has no 3-sunflower.

If a nonempty trace `T` meets both copies or occupies more than three
blocks, it is contained in no member. Otherwise let `Q` be its occupied
outer positions within one copy, `q = |Q|`, and let `T_i` be its
nonempty trace in block `i ∈ Q`. Counting choices gives

`d_G(T) = d_H(Q) · 10^(3−q) · ∏_(i∈Q) d_H(T_i)`.

Each positive-codegree factor satisfies
`3^|T_i| d_H(T_i) ≤ max(15,18,27) = 27`. Consequently
`3^|T| d_G(T) ≤ d_H(Q) · 10^(3−q) · 27^q`. The three bounds at
`q = 1, 2, 3` are 13,500, 14,580 and 19,683, all below 20,000.
Also `3^9 = 19,683 < 20,000`. Together these are the strict spread
and size inequalities at `r = 3); the same family works for `r = 1, 2)
by monotonicity.

The Python script independently computes the width-nine codegree profile
`(2500,1000,500,100,40,20,5,2,1)`. Its exact comparisons make the
size-nine term the minimum, so the product rule applies at every
positive `r < 20000^(1/9)` and every multiple of width 9. No
optimality at width 9 or sufficiency at `r = 4` is claimed.

### Reproduction

From the repository root:

```sh
python3 programs/sunflower/search_spread.py
proof="$PWD/programs/sunflower/Spread.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

The Lean file checks the finite seed and the numeric bounds for the
compressed width-nine calculation by kernel reduction; the combinatorial
substitution and codegree factorization above are plain-math arguments.
Tested with Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

## S3 — The word-space constant must be at least `r` for `r = 3, 4`

In [Left to Solve's word-space step](https://lefttosolve.com/api/problems/Erdos20.erdos_20.R1.H2),
a family `W` of words in `[m]^n` is `r`-free when no `r` distinct words are,
in every coordinate, either all equal or pairwise distinct. The step asks for
a constant `D` with `|W| ≤ D^n` for every `r`-free `W`, every `n` and every `m`.
Since the bound is monotone in `D`, one `r`-free family with
`|W| > (r−1)^n` excludes every `D ≤ r − 1`.

- `r = 3`: the nine-word cap
  `{000, 101, 102, 110, 120, 211, 212, 221, 222}` in `[3]^3` is 3-free,
  and `9 > 2^3`. Over `[3]`, the 3-free condition says the family contains no
  line of `AG(n,3)`, so these are cap sets.
- `r = 4`: the 28 words `{0,1} × [3]^2`, together with `200, 201, 202, 210,
  211, 213, 222, 232, 320, 321` in `[4]^3`, are 4-free, and `28 > 3^3`.

So `D ≥ 3` at `r = 3` and `D ≥ 4` at `r = 4`. The trivial family `[r−1]^n`
only gives `D ≥ r − 1`. Products of `r`-free families are `r`-free,
coordinate by coordinate, so these witnesses give exponential growth rates
of at least `9^(1/3) ≈ 2.080` and `28^(1/3) ≈ 3.037`. [Words.lean](Words.lean)
proves both bounds against a definition copied from the step; the checks
are kernel decisions over the finite families. At `r = 4`, every four-petal
pattern contains a three-petal pattern, so the file checks the fourth word
only above the triples that form a three-petal pattern.

### Exact small cases at `r = 3`

[search_words.py](search_words.py) encodes the 3-free condition as SAT
(`python-sat`, CaDiCaL). A family of `s` words uses at most `s` letters per
coordinate, so alphabet `m = s` is complete for size `s`.

| `n` | Alphabet | Largest 3-free family |
| ---: | --- | ---: |
| 2 | any | 4 (exact; size 5 is UNSAT at `m = 5`) |
| 3 | `m = 3` | 9 (the maximum cap in `AG(3,3)`) |
| 3 | `m = 4` | 12 (size 13 UNSAT) |

At `n = 3` no completeness is claimed beyond `m = 4`; SAT also found no size-13
family at `m = 5`. A length-three word family is a 3-partite 3-uniform family, so its size is at most
20, the 3-uniform maximum, which is below `3^3`. Excluding `D = 3` at `r = 3` therefore needs
length `n ≥ 4`.

### Reproduction

```sh
pip install python-sat
python3 programs/sunflower/search_words.py
proof="$PWD/programs/sunflower/Words.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

## S4 — The word-space constant must be at least `r` for every `r ≥ 3`

Let `k = r − 1 ≥ 2` and write a word as `(a,b,c)`. Use these slices
by first letter:

- For `0 ≤ a < k−1`, use all `k²` pairs `(b,c)` in
  `{0,…,k−1}²`.
- At `a = k−1` (slice X), use `k` fresh columns in each of the rows
  `b = 1,…,k−1`: take `c = k + (b−1)k + j` for `0 ≤ j < k`.
  In addition, use column `c = k−1` at the `k` rows
  `b ∈ {0} ∪ {k,…,2k−2}`.
- At `a = k` (slice Y), use the `k−1` pairs `(0,c)` with
  `0 ≤ c < k−1`.

The pieces are disjoint and the size is
`(k−1)k² + (k−1)k + k + (k−1) = k³+k−1 = (r−1)³+r−2`.

Suppose there were `r = k+1` distinct words with each coordinate
constant or pairwise distinct. If the first coordinate is constant,
the square slices have fewer than `r` letters per coordinate, and Y
has fewer than `r` words. In X each row and column has at most `k`
words, ruling out a constant row or column. If both coordinates are
pairwise distinct, the words must use distinct lines of the cover
consisting of rows `1,…,k−1` and column `k−1`; that cover has only
`k` lines.

If the first coordinate is pairwise distinct, there is one word from
each slice. A fresh-column word from X differs in row from the Y
word, while all selected rows are then in `{0,…,k−1}`. A special-column
word from X differs in column from the Y word, while all selected
columns are then in `{0,…,k−1}`. In either case the indicated
coordinate is not constant and cannot supply `k+1` distinct letters.
This rules out the pattern in all cases.

Thus every integer bound `D` permitted by [`R1.H2`](https://lefttosolve.com/api/problems/Erdos20.erdos_20.R1.H2)
must satisfy `D ≥ r`. This does not show that `D = r` suffices or
exclude it. The construction has 9, 29, 67 and 129 words for
`r = 3, 4, 5, 6`, respectively.

### Reproduction

[Words.lean](Words.lean) proves the general construction and bound.
[search_s4.py](search_s4.py) independently checks the four instances
by exhausting the choices of constant coordinates and searching for
a matching in the remaining coordinates.

```sh
python3 programs/sunflower/search_s4.py
proof="$PWD/programs/sunflower/Words.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

## S5 — No three-petal counterexample through length four

For arbitrary alphabet, a 3-free family of length four has at most 72
words by the elementary argument below, or at most 68 using a published
intersecting bound. In particular, beating `3^n` requires `n ≥ 5`.

Call a word family *intersecting* if every pair agrees in some coordinate.
Write `I_j` for the largest intersecting 3-free family of length `j`
over arbitrary finite alphabets. We have `I_1 = 1` and `I_2 = 2`: in two
coordinates any intersecting family lies on a single row or column, where
three distinct words form a sunflower. An unrestricted 3-free family of
length two has at most four words: as a bipartite graph it has maximum
degree two and no matching of size three. Its components are paths and
even cycles, each with a matching of at least half its edges.

### Intersecting triples of coordinates

Every intersecting family of length three has a cover by at most two
coordinate-symbol pairs. If no pair of distinct words agrees in exactly
one coordinate, any two words that agree in two coordinates give a cover
by those two common coordinate-symbol pairs: a word missing both cannot
meet both at their different third letters. A family of size at most one
already has a cover. Otherwise write the two words agreeing once as
`(a,b,c)` and `(a,b′,c′)`. If `a` does not cover the family, a word missing
it must use `(b,c′)` or `(b′,c)` in the last two coordinates. Relabel the
two words if needed so this word is `(a′,b,c′)`. If `(1,a)` and `(2,b)`
do not cover the family, a word missing both must be `(a′,b′,c)` to meet
all three displayed words. Any word missing `a,a′` in coordinate one
would then have to meet all four words using only coordinates two and
three. The only pairs meeting the first two are `(b,c′)` and `(b′,c)`;
each misses one of the last two. So `(1,a),(1,a′)` is a cover in this case.

For an intersecting 3-free family, a cover with both pairs in one coordinate
gives two slices of size at most four. If one slice has at least three words,
it contains two words differing in both remaining coordinates since `I_2 = 2`.
Every word of the other slice must use one of the two crossed pairs in those
coordinates. If both crossed pairs occur, the first slice is in turn confined
to the original two pairs, a contradiction. Thus the total is at most five
in this case, and at most four if both slices have size at most two.

If the cover pairs are in distinct coordinates, write them as `(1,a),(2,b)`.
If either exact singleton cover class is empty, a single pair covers the
whole family, of size at most four. Otherwise every word containing just
`(1,a)` must agree with every word containing just `(2,b)` in coordinate
three. Thus both classes have a fixed third letter. Each has size at most
two (three words with two fixed letters form a sunflower), and so does the
class containing both cover pairs. This proves `I_3 ≤ 6`.

### Exact traces around an anchor

Fix a word `u` in a nonempty 3-free family of length `n`. The trace of a
word is the set of coordinates where it agrees with `u`. Within a proper
trace class `T`, delete the coordinates of `T`. The residue family is
3-free, and it is intersecting: two residues differing everywhere would
form a sunflower with `u`, constant on `T` and all distinct off it. Thus
the class has size at most `I_(n−|T|)`. The full trace contributes only `u`.

In an intersecting family of length four, the empty trace is absent and
two complementary proper trace classes cannot both occur: words in these
classes disagree in every coordinate. The four singleton/triple pairs of
classes contribute at most six apiece and the three double/double pairs at
most two apiece. So `I_4 ≤ 1 + 4·6 + 3·2 = 31`. In an arbitrary 3-free
family of length four, count all proper classes independently to get
`|W| ≤ 1 + 4·6 + 6·2 + 4·1 + 31 = 72`. The stronger `I_4 ≤ 27` follows
from [Axante et al., §6](https://arxiv.org/html/2609.06175#S6), since words
encode four-element sets of coordinate-symbol pairs. Substituting 27 gives
`|W| ≤ 68`. The same anchor count at length three gives
`|W| ≤ 1 + 3·2 + 3·1 + 6 = 16`. Length two was covered above, and the
length-zero and length-one bounds are one and two, respectively. A width-five
counterexample must use at least four letters in each coordinate: with
at most three letters in one coordinate, its slices total at most
`3·72 = 216` words.

### Width-five search

`python3 programs/sunflower/search_s5.py` makes 32 greedy attempts per
alphabet size from four through seven, alternating fresh starts with
perturbations of a product of the 12-word witness from S3 and a binary
square. From a selected pair, the search blocks all third words that agree
on its equal coordinates and avoid both letters on its unequal ones. It
independently checks the resulting families by enumerating triples. The
best sizes were 49, 55, 64 and 66, respectively, short of the target of 244.
These are lower bounds only. A three-star induction attempt is recorded in
the [graveyard](GRAVEYARD.md#s5--induction-using-a-cover-by-three-coordinate-symbol-pairs).

This finite-width result is not a proof of [`R1.H2`](https://lefttosolve.com/api/problems/Erdos20.erdos_20.R1.H2),
which quantifies over all lengths and petal counts. OpenAI's
[`fixedBase_words`](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Sunflower/FixedBase.lean)
instead proves existence of an alphabet-independent base without asserting
`D = r`.
