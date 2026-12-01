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

## S6 — No three-petal counterexample at length five

Every 3-free family of length-five words, over any alphabet, has at most
**241** members, less than `3^5 = 243`. Together with S5 this shows that
any counterexample to `D = 3` must have length at least six. The bound uses
exact traces and two small exhaustive checks. Reproduce both checks with
`python3 programs/sunflower/check_s6.py` (Python standard library only).

Write `G_n` and `I_n` for the unrestricted and intersecting maxima,
respectively, as in S5. A family is intersecting if every pair of distinct
words agrees somewhere. Fix an anchor `u` in a 3-free family and let
`C_T` be the class of words agreeing with it in exactly the coordinates
of `T`. The full trace is the anchor alone. By S5, every other class
after deleting its fixed coordinates is intersecting and 3-free, so
`|C_T| ≤ I_(n−|T|)`. Also, in an intersecting family, complementary
proper traces cannot both occur. Fixing any coordinates and deleting them
always leaves a 3-free family; this will also be used to bound individual
fibers. A slice at a coordinate-symbol pair is the set of words containing
that pair, and its size is the degree of the pair.

### Length three: `G_3 ≤ 12`

It suffices to exclude size 13. By `I_3 ≤ 6` (S5), at least six other words
have nonempty traces at each anchor. With `I_2 = 2` and `I_1 = 1`, at most
five of these traces can avoid any particular coordinate: two singleton
classes of size at most two and one double class of size at most one.
Thus every used letter in each coordinate has degree at least two. Every
degree is at most `G_2 = 4`.

If the anchor's letter at coordinate `i` has degree two, exactly one
proper trace containing `i` occurs, with one word. The five allowed
words with nonempty trace avoiding `i` must all occur. The trace
containing `i` cannot be double, since one other coordinate would then
have degree at least five, counting the anchor. Hence the other two
letters of this anchor both have degree four. In particular the sets of
words with degree-two letters in different coordinates are disjoint.
Writing `L_i` for the number of words at letters of degree two and
`H_i` for the number at letters of degree four in coordinate `i`, we
have `L_j + L_k ≤ H_i` for the other two coordinates `j,k`.

The checker lists partitions of 13 into degrees 2, 3 and 4, up to
permuting coordinates and letters, and keeps the six triples of
partitions satisfying these inequalities. For each profile it visits
every selection of slices with the specified sizes, pruning only
sunflower triples and exceeded degrees. For the first slice it keeps
the least representative under degree-preserving letter permutations
in the other coordinates; these permutations preserve the full problem.
All six profiles are infeasible. The search covers arbitrary alphabets
because every used letter is relabelled by its slot in a degree
partition.

### Length four: `I_4 ≤ 15` and `G_4 ≤ 48`

First consider an intersecting family. If some slice has size at least
nine, let `A` be its length-three projection. Every outside word
projects to a word hitting (agreeing somewhere with) every member of
`A`. Any two distinct such hitters must disagree everywhere. In fact,
if they differ in one coordinate, `A` is covered by the two common
letters, giving at most `2 G_2 = 8`. If they differ in two, either a
member uses their common letter or it uses one of two crossed pairs of
letters, giving at most `G_2 + 2 G_1 = 8`. Three different hitters
therefore force each member of `A` to hit them in three distinct
coordinates, giving at most six words. With one hitter there are at
most two outside words (all other coordinates fixed). With two hitters
actually used, the outside words of the two types must agree in the
deleted coordinate, so each type has just one word. The whole family
thus has at most `G_3 + 2 ≤ 14` words.

It remains to assume all degrees are at most eight and to use traces
at any anchor. Call a singleton trace large if its size is at least
three. Two large singleton classes at indices `i,j` project to
cross-intersecting families on the other two coordinates (every pair
across the projections shares a letter). Each projected pair has at
most two lifts. If one projection contains a disjoint pair, the other
projection must use both crossed pairs, since its class has size at
least three. This forces the first projection to consist of the original
two disjoint pairs. Its lifts from the two pairs must share a letter in
the remaining residue coordinate, by intersection within the exact
trace class. This fixes that letter throughout the first class, leaving
only two words, a contradiction. Thus the union of the projections is
intersecting on two coordinates and has a common coordinate-symbol pair.
Each large singleton class has at most one additional fixed coordinate
beyond its trace, since fixing two more would leave at most two words.
It follows that if there are at least two large singleton classes they
all fix the same additional pair `(k,c)`, where `k` is outside their
indices. Any double trace missing a large singleton's index must meet
that class on the sole common residue coordinate, which must be the
class's additional fixed coordinate. In particular, if there are
at least two large singleton classes, every double trace missing one of
those indices lies in the slice `(k,c)`.

- With no large singleton, its four complementary pairs with triple
  traces contribute at most two each. The three double/double pairs
  contribute at most two each. With the anchor, this is at most 15.
- Three large singleton classes would give degree at least nine at
  `(k,c)`, excluded here. With exactly two large classes at `i,j`, all
  double traces except possibly `{i,j}` lie in the slice `(k,c)`.
  Let `l` be the fourth coordinate. The singleton class at `l` also
  lies in the slice: a word in it not using `(k,c)` could meet every
  member of the large class at `i` only if that class also fixed the
  letter at `j`. Thus the outside words are bounded by one anchor,
  two from `{i,j}`, two from the singleton at `k` or its complement,
  and one from the complement of the singleton at `l`. This gives at
  most `8 + 1 + 2 + 2 + 1 = 14`.
- With only one large singleton at `i`, at most one double trace avoids
  `i`: each such trace forces a different additional fixed coordinate
  in the large class. The original slice fixing `u_i` has size at
  most eight. Outside it there are at most six from the three other
  singleton/complementary triple pairs, and at most two from the
  double trace avoiding `i`. If the total is 16, this double trace
  `T` and all three other singleton classes must have size two.
  The double and the large singleton class fix the same letter at
  the remaining coordinate `k` outside `T ∪ {i}`. Each singleton
  class indexed by `j ∈ T` also uses this letter: to hit all words
  of the large class without it would require that class to fix a
  second additional letter. The common slice thus contains at least
  `3 + 2 + 2 + 2 = 9` words, a contradiction.

For the unrestricted bound it suffices to rule out size 49. At every
anchor, let `s` be the number of words with singleton trace, and `b`
the number with proper nonempty trace. Then `s ≤ 4 I_3 ≤ 24` and
`b ≥ 49 − 1 − I_4 ≥ 33`. Summing the degrees of the anchor's four
letters counts the anchor four times and the other words by their trace
sizes, giving at least `4 + 2b − s ≥ 46`. Each individual degree is
at most `G_3 ≤ 12`, so each is at least ten. In any coordinate, 49
words need at least five used letters, of total degree at least 50,
impossible. Therefore `G_4 ≤ 48`.

### Length five: the intersecting bound `I_5 ≤ 92`

We first bound an intersecting 3-free length-four family whose projection
onto three coordinates must hit two disjoint words in those coordinates.
Relabel the two words as `000` and `111`. The projected words either
are one of the six mixed binary words (vertices), or have a zero at
`i`, a one at `j ≠ i` and a nonbinary letter in the remaining
coordinate (interiors, six ordered pairs `ij`). The full cone for
`ij` includes its interior and its two incident vertices, i.e. the
two binary words with those fixed entries.

The checker enumerates the integer sizes of the twelve disjoint pieces:

- Each vertex has at most two lifts. Complementary vertices combined
  have size at most two; if both occur, they can meet only on the
  private fourth coordinate, so each occurs once.
- Each full cone has at most `G_2 = 4` words. Opposite cones `ij,ji`
  must cross-intersect on the remaining two coordinates. If one has
  at least three words it contains a disjoint pair in those
  coordinates (`I_2 = 2)); if the other contains both crossed pairs
  it would force the first down to two. Thus the other has size
  at most one.
- Two nonopposite interiors having neither the same zero position
  nor the same one position can meet only in the private coordinate.
  If both occur, they all fix the private letter and each has at most
  two words. The same restriction applies to an interior and a vertex
  in the opposite cone: if both occur, the interior has at most two
  words and the vertex has at most one.

The maximum allowed by these integer constraints is 12. This is an
upper bound even if some assignments do not lift to word families.

Now take two different singleton traces of an intersecting length-five
family and project each onto their three common residue coordinates.
If one projection has a disjoint pair, every word of the other class
must meet both projected words there. The preceding bound gives size
at most 12 for the other class. Otherwise the projections themselves
are intersecting, and their four-coordinate lifts also have size at
most 12. To see the latter claim, use S5's two-pair cover of an
intersecting family of triples. A cover by a single pair gives at most
`G_3`. If the two cover pairs are in the same coordinate, the two
classes cross-intersect on the other two projected coordinates.
If both use at least three projected pairs on those coordinates,
neither can contain a disjoint pair, since the other would then be
confined to two crossed pairs. The union therefore fixes another
letter, giving at most `G_3` again. Otherwise one class uses at
most two projected pairs and has at most four lifts; the other
must meet one chosen projected pair, giving at most `2 G_2 = 8`
words. If the cover pairs are in different coordinates, the two
exact singleton cover classes, if both present, must fix the same
third projected letter to meet each other. Each then has at most
`G_2 = 4` lifts, as does the class containing both cover pairs.
If one is absent, the other cover pair alone suffices. Thus **at most
one singleton trace has size above 12**.

For a singleton trace at `i` of size at least nine and a double
trace `T` of size at least three not containing `i`, project both
classes onto their two common residue coordinates. A disjoint pair
in the singleton projection confines the double projection to two
crossed pairs. Each has at most two lifts, so both must occur.
They force the singleton projection to at most two pairs of at most
four lifts each, impossible. The singleton projection is therefore
intersecting and fixes a letter. This is the singleton class's
unique additional fixed pair, because fixing two leaves at most
`G_2 = 4` words. The double class must fix this same pair: to meet
all of the singleton class without using it would force the singleton
class to fix the other shared coordinate as well. In particular the
double class has size at most four.

Let `k` be the number of singleton classes with size at least nine,
`m` the number of double classes of size at least three, and `h`
the number of double classes of size at least five. Each of the
`k` singleton indices rules out at least three double traces from
counting toward `m`: if its extra fixed coordinate is `j`, these
are the three pairs containing `j` but not the singleton index;
if it has no extra fixed pair, every double trace missing its
index is ruled out. With two different singleton indices the two
three-pair exclusion sets cannot coincide: their common element
determines `j` and their missing element determines the excluded
singleton index. Thus `m ≤ 7` for `k = 1` and `m ≤ 6` for
`k ≥ 2`. When `k = 5`, each double trace misses three such
indices; a double of size at least three would have to use all
three of their additional fixed pairs. Since it cannot fix two
extra coordinates and still have three words, the three singleton
classes must share one extra pair. Its coordinate would lie outside
the double trace and hence be one of the three singleton indices,
contradicting that the fixed pair is additional. So `m = 0` then.

Two disjoint double traces can meet only on the sole coordinate
outside both traces; if both are nonempty they must fix a common
letter there and have sizes at most four. The `h` traces are
therefore a pairwise-intersecting collection of pairs, at most four
(a star or triangle). Each must contain every singleton index counted
in `k`, so `h ≤ 1` for `k = 2` and `h = 0` for `k ≥ 3`.

For each singleton/quadruple complementary pair of traces, the
quadruple class has size at most one. Thus their total contribution
is bounded by 40 if `k = 0`, and by
`15 + 12(k−1) + 8(5−k)` otherwise. Each double/triple
complementary pair contributes at most two unless its double class
has size at least three, so their total is at most `20 + 2m + 2h`.
Including the anchor gives the following bounds:

| `k` | Singleton/quadruple sum | `m` bound | `h` bound | Total |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 40 | 10 | 4 | 89 |
| 1 | 47 | 7 | 4 | 90 |
| 2 | 51 | 6 | 1 | 86 |
| 3 | 55 | 6 | 0 | 88 |
| 4 | 59 | 6 | 0 | 92 |
| 5 | 63 | 0 | 0 | 84 |

### Finishing the unrestricted width-five bound

At any anchor in an arbitrary nonempty 3-free family, write `s,p,t,q`
for the total numbers of words with trace sizes one through four.
The slice bound gives `s + 2p + 3t + 4q ≤ 5(G_4−1) ≤ 235`.
Trace bounds give `s ≤ 5I_4 ≤ 75` and `p ≤ 10I_3 ≤ 60`.
Hence `3(s+p+t+q) ≤ 235 + 2·75 + 60 = 445`. At most 148
other words meet the anchor, and at most `I_5 ≤ 92` miss it.
Including the anchor gives `G_5 ≤ 1 + 148 + 92 = 241`.

This does not bound all lengths with base three or settle the
[Left to Solve word-space step](https://lefttosolve.com/api/problems/Erdos20.erdos_20.R1.H2),
which asks for a possibly different base for each petal count that works
at every length.

## S7 — Exact small maxima and product lower bounds

Let `M(n)` be the largest size of a 3-free length-`n` word family over
any finite alphabet (`G_n` in S6). The width-two upper bound in S5 holds
over every alphabet, and the binary square attains it: `M(2) = 4`.
S6 excludes size 13 at width three over every alphabet, and the
four-letter family below attains 12, so `M(3) = 12`:

```text
000 023 113 121 122 133 200 223 301 302 310 330
```

The [SAT script](search_words.py) independently finds these lower
witnesses and excludes five words at width two over five letters
(enough for any hypothetical five-word family). Its width-three UNSAT
check over four letters alone would not cover arbitrary alphabets;
that direction uses [S6](#s6--no-three-petal-counterexample-at-length-five).

### Products

Concatenating the words of two 3-free families gives a 3-free family.
If three concatenations satisfy the sunflower coordinate condition,
each block separately satisfies it. The three block words must be
identical by 3-freeness: a block with two equal words but a different
third word would already have a coordinate with exactly two equal
letters. Thus both blocks are constant across the three concatenations.
[Words.lean](Words.lean) proves this for any petal count and checks the
cardinality and 3-freeness of the width-three witness.

Relabel both alphabets into a common one, so `M(a+b) ≥ M(a)M(b)`.
By Fekete's lemma on `log M(n)`, the optimal real base is both
`sup_{n≥1} M(n)^(1/n)` and `lim_{n→∞} M(n)^(1/n)`. A product of `t`
copies of an `s`-word width-`n` witness has `s^t` words at width `nt`.
In particular, any witness with `s > 3^n` disproves base three at
infinitely many lengths. The width-three witness gives the real
lower bound `12^(1/3) ≈ 2.2894`, already forcing an integer base of
at least three.

### Search lower bounds at widths four and five

[The seeded greedy search](search_products.cpp) found 27 words at width
four over eight letters and 72 at width five over six letters. It
independently checks every triple in each returned family. These are
lower bounds, not evidence of optimality. The best base witnessed here
is `72^(1/5) ≈ 2.3522`. Neither search approached a counterexample:
27 is one third of `3^4 = 81`, and 72 is under 30% of `3^5 = 243`.

```sh
g++ -std=c++17 -O3 programs/sunflower/search_products.cpp -o /path/to/search_products
/path/to/search_products 4 8 3000
/path/to/search_products 5 6 3000
python3 programs/sunflower/search_words.py  # requires python-sat
python3 programs/sunflower/check_s6.py      # arbitrary-alphabet upper bound
```

The seed and shuffle order are deterministic for a fixed C++ standard
library implementation. Here are the witnesses from the GNU build:

```text
1100 1130 1134 1235 1535 1602 1604 1665 1675 2637 3135 3605 4103 4106
4120 4140 4337 4500 4617 4633 4636 4667 4700 4737 5605 6135 7637

00032 00055 02310 02313 02342 02352 11312 11341 11345 11352 12121 12140
12210 12230 12243 12244 12421 12440 12522 12525 12531 12551 13301 13305
13330 13350 14300 14342 15300 15342 20012 20030 20034 20042 22303 22304
22335 22345 30113 30114 30131 30141 30202 30211 30403 30405 30432 30442
30502 30511 31003 31020 31025 31033 33010 33015 33031 33041 34011 34023
35011 35023 40015 40025 40050 40054 42305 42312 50032 50055 52305 52312
```

## S8 — Set-to-word lifting refutes `D = 3` and gives base at least `√10`

Any `k`-uniform `r`-sunflower-free set family `H` on `v` points lifts an
`r`-free word family `W` of length `n − k` over `[m]` to an `r`-free word
family of length `n` over `[m + 1]` of size `|H| · |W|`, for every `n ≥ v`.
Iterating this lift transfers set-space exponential lower bounds directly to
word space. Combined with the Abbott–Hanson–Sauer self-substitution of the
ten-triple projective-plane seed, this refutes `D = 3` (`D ≥ 4`) for three
petals and raises the proved real word-space base from `72^(1/5) ≈ 2.3522`
to `√10 ≈ 3.1623`.

### Set-to-word lift

Embed `[v]` into the first `v` coordinates of `[n]`. For each `S ∈ H` and
`u ∈ W`, define the lifted word `liftWord(S, u) ∈ [m + 1]^n` by placing `0`
on the `k` coordinates of `S` and placing the shifted letters `u_i + 1` in
increasing coordinate order on the `n − k` coordinates of `[n] \ S`. Because
`0` marks `S` uniquely and the remaining coordinates recover `u`, the map
`(S, u) ↦ liftWord(S, u)` is injective, giving `|H| · |W|` distinct words.

Suppose `r` lifted words `(S_1, u_1), …, (S_r, u_r)` form a word sunflower:
every coordinate is either constant or pairwise distinct. If `x ∈ S_a ∩ S_b`
for `a ≠ b`, then coordinate `x` has value `0` in both words `a` and `b`,
so it cannot be injective and must be constant `0`; hence `x ∈ S_c` for all
`c`. Thus all pairwise intersections `S_a ∩ S_b` (`a ≠ b`) are equal. Since
`H` is `r`-sunflower-free and uniform, all `S_i` are equal to a single set
`S_0`. Restricting to `[n] \ S_0` then yields a word sunflower among
`u_1, …, u_r ∈ W`, so all `u_i` are equal as well.

Starting from the single empty word at length `v`, `t` iterations of this
lift produce an `r`-free word family of length `v + tk` and size `|H|^t`
over an alphabet of size `t + 1`.

### Small-length and asymptotic consequences for three petals

- **Width six:** lifting the ten-triple projective-plane seed (`k = 3, v = 6`)
  with the 12-word length-three family from S3 yields 120 pairwise-intersecting
  3-free words of length 6 (`I_6 ≥ 120`, disjoint doubling gives `M(6) ≥ 240`,
  base `240^(1/6) ≈ 2.4929`).
- **Refuting `D = 3`:** applying `t = 125 · 73 = 9,125` lift iterations to
  the 20,000-member width-nine family on 72 points from S1 produces a 3-free
  word family of length `72 + 9,125 · 9 = 82,197` and size `20,000^9125`.
  Since `3^1126 < 20,000^125` (checked via Bernoulli's inequality on
  `20,000 = 3^9 + 317`), we have `3^82197 ≤ 3^(1126·73) < 20,000^(125·73)`,
  forcing `D ≥ 4` for every valid integer base `D`.
- **Base `√10`:** iterating Abbott–Hanson–Sauer self-substitution `s` times
  from the ten-triple seed produces an intersecting 3-sunflower-free
  `3^s`-uniform family of size `10^((3^s − 1)/2)` on `6^s` points. Lifting
  this family `t` times beats `(p/q)^n` for every rational `p/q < √10`.

### Reproduction

[Lift.lean](Lift.lean) proves `exists_setToWordLift`, `iterated_setToWordLift`,
`exists_ahs_intersecting`, `exists_width9_20000`, `word_base_ge_four_three`,
and `word_base_beats_lt_sqrt10` with no `sorry`, `axiom`, or `native_decide`
(axioms checked: `propext`, `Classical.choice`, `Quot.sound`).

```sh
proof="$PWD/programs/sunflower/Lift.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

## S9 — Word space and set space have the same base

For fixed `r ≥ 2`, let `M_r(n)` be the maximum size of an `r`-free word
family of length `n` over any finite alphabet, and let `f(k,r)` be the
least size forcing an `r`-sunflower in a `k`-uniform set family. Then

```text
limsup_n M_r(n)^(1/n) = sup_{n ≥ 1} M_r(n)^(1/n)
                     = sup_{k ≥ 1} (f(k,r) − 1)^(1/k).
```

Encode a word `w` by its graph `{(i, w_i) : i ∈ [n]}`. This is injective
and gives an `n`-uniform family of the same size on `nm` points for an
alphabet of size `m`. If the graphs have equal pairwise intersections,
any letter appearing at a coordinate in two petals appears there in all
petals. Thus each coordinate is constant or injective, and word freeness
forces the petals to coincide. Conversely, a constant coordinate adds
the same point to all pairwise intersections, and an injective one adds
none. For uniform sets the tuple definition of freeness agrees with the
usual distinct-petal definition: a repeated petal in a sunflower tuple
is contained in every other petal by equality of intersections, and
uniformity makes them equal.

The encoding gives `M_r(n) ≤ f(n,r) − 1`. In the reverse direction,
[S8](#s8--set-to-word-lifting-refutes-d--3-and-gives-base-at-least-10)
turns any `k`-uniform free family of size `h` on `v` points into `h^t`
words of length `v + tk`. Taking roots and letting `t → ∞` gives a word
limsup of at least `h^(1/k)`. Taking the supremum over all set families
proves the equality, not a per-width equality. In particular, beating
`√10` in three-petal word space is equivalent to beating the
Abbott–Hanson–Sauer base in uniform set space.

### Reproduction

[Equiv.lean](Equiv.lean) proves `exists_wordToSet` and
`word_base_le_set_base` for every `r`; the base equality above combines
this direction with S8's `iterated_setToWordLift`. The two S9 theorems
report only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
proof="$PWD/programs/sunflower/Equiv.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

## S12 — Upper bounds for highly intersecting seeds

**Bound.** Let `k ≥ 5`. A 3-sunflower-free `k`-uniform family whose distinct
members meet in at least `k − 3` points has at most
`1 + k + 3·C(k,2) + 4·C(k,3)` members, where `C(k,j)` is a binomial
coefficient. In particular, a width-five intersecting seed of size at
least 101 must have a pair meeting in exactly one point (the bound for
2-intersecting families is 76). A width-six intersecting seed of size
at least 317 must have a pair meeting in at most two points (the bound
for 3-intersecting families is 132). These exclusions hold on arbitrary
ground sets and do not rule out the two targets for ordinary intersecting
families.

### Cross-2-intersecting triple residues

Let `H, J` be families of triples with every triple of `H` meeting every
triple of `J` in at least two points. Suppose no pair occurs in three
triples of `H`. If `J` is nonempty, fix `B ∈ J`. Every triple of `H`
contains a pair of `B`, and each of its three pairs occurs at most twice.
If `B ∈ H`, there are at most four triples, since `B` itself uses all three
pairs. Otherwise, each triple contains exactly one pair of `B` and
`|H| ≤ 6`.

If `|H| ≥ 5`, all three pair classes are nonempty and at least two have
size two. Any `B' ∈ J` containing at most one point of `B` meets a triple
from a class avoiding that point in at most one point. If `B'` contains
exactly two points of `B`, choose one of the size-two classes other than
the class of that pair. Its two triples have different points outside
`B`; at least one of them misses the outside point of `B'` and meets
`B'` in only one point. Hence `B'=B`. In short, `|H| ≥ 5` forces
`|J| ≤ 1`, and `|H| ≥ 7` forces `J` empty.

### Summing the trace sizes

Fix a member `A` of a nonempty family, and group the other members by
their exact intersection `T` with `A`. On deleting `T`, the resulting
residues are intersecting and 3-sunflower-free: disjoint residues would
give a sunflower with `A`, and a sunflower of three residues would lift
by adjoining `T`. If `|T| = k−1` there is at most one residue, and if
`|T| = k−2` there are at most three (an intersecting graph without a
three-edge star is contained in a triangle or has at most two edges).
The full trace contributes just `A`.

The remaining traces have size `k−3`. Write `n_X` for the size of the
class with missing triple `X = A \ T`. Each `n_X ≤ 10` by the intersecting
triple bound ([S9 in the graveyard](GRAVEYARD.md#s9--intersecting-seeds-for-substitution)).
Join two missing triples `X,Y` by an edge when `|X∩Y| ≤ 1`. The traces
then share at most `k−5` points, so any two members of the two classes
must meet in at least two points outside `A`. No pair occurs in three
residues in either class (such triples give a sunflower). The cross-2
bound above therefore applies across every edge.

Let `H = {X : n_X ≥ 5}`, and let `N(H)` be its set of neighbors. The
cross-2 bound makes `H` independent and gives `n_Y ≤ 1` on `N(H)`.
Relative to allowing four in every class, each `X ∈ H` adds at most six
and each neighbor loses at least three. Thus it suffices to show
`|N(H)| ≥ 2|H|`, apart from cases handled directly.

- For `k ≥ 6`, the triples of `H` pairwise share two points. Such a
  collection either shares a common pair or lies in a single 4-set: take
  two triples `abc, abd`; any triple avoiding the pair `ab` must be
  `acd` or `bcd`, excluding every `abe` with `e` outside `abcd`.
  Hence `|H| ≤ max(4,k−2) = k−2`. If `H` is nonempty, the neighbors
  of any one of its triples already number
  `3·C(k−3,2) + C(k−3,3) ≥ 2(k−2)`.
- For `k = 5`, the complements of the missing triples are pairs and
  adjacency means disjointness of the pairs. Every pair has three
  neighbors, and two different intersecting pairs have one common
  neighbor. For `|H| ≤ 3`, inclusion–exclusion gives
  `|N(H)| ≥ 3|H| − C(|H|,2) ≥ 2|H|`.
  Otherwise `H` is the four pairs through a point (larger intersecting
  pair families are impossible), and all six other pairs are neighbors.
  Write `m` for the number of classes in `H` of size five or six. Any
  nonempty neighboring class must be adjacent to one of these, because
  a class of size at least seven has only empty neighbors. The `m`
  classes lose at least `4m` from the cap of ten each, and the neighbors
  contribute at most `3m` in total. The sum is at most `40 − m ≤ 40`.

Thus the classes indexed by missing triples contribute at most
`4·C(k,3)`. Adding the other trace sizes proves the bound. The argument
uses exact-trace residues as in [Axante et al., §6.2](https://arxiv.org/html/2609.06175#S6.SS2);
the neighbor count uses the stronger pairwise intersection of the
original family, not a symmetry or support assumption.
[The regression tests](test_trace_bounds.py) enumerate the cross-2
local configurations and the trace-size relaxation at widths five and six.

```sh
python -m unittest discover -s programs/sunflower -p test_trace_bounds.py
```
