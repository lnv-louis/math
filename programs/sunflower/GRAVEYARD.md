# Graveyard

## S2 — `σ > 4` from width-four or width-five seeds

Retired. The size condition of [`R2.H2`](https://lefttosolve.com/api/problems/Erdos20.erdos_20.R2.H2)
needs `r^m < |G|`, so `σ(G) ≤ |G|^(1/m)`. Write `g(m)` for the largest
3-sunflower-free `m`-uniform family. A maximal pairwise-disjoint subfamily
has at most two members, so at most `2m` points meet every member. The link
of each point is 3-sunflower-free and `(m−1)`-uniform. Hence
`g(m) ≤ 2m·g(m−1)`. With `g(4) ≤ 83` ([Axante et al.](https://arxiv.org/abs/2609.06175)),
`g(5) ≤ 830 < 4^5`, and `g(4) < 4^4`. Thus no width-four or width-five seed
has `σ > 4`. Disjoint products preserve `σ` ([S1](RESULTS.md#product-rule)),
so their products cannot either.

Still open: substitutions, as in the width-nine witness. These change `σ`,
but they would have to give a 3-sunflower-free family with more than `4^m`
members. The best growth rate in the [literature map](LITERATURE.md) is
`10^(1/2) ≈ 3.16`.

## S5 — Induction using a cover by three coordinate-symbol pairs

A cover by three pairs `(coordinate, letter)` would give a factor-three
link induction toward `D = 3`, but such a cover need not exist. Take
`{000, 011, 101, 110}` and a disjoint-alphabet copy
`{222, 233, 323, 332}`. In each block every pair agrees in exactly one
coordinate, and every triple has a coordinate with exactly two equal
letters. A mixed triple is blocked where its two words from the same
block agree. The union is thus 3-free. Neither block can be covered by
one pair and no pair meets both blocks, so a cover needs at least four
pairs. Fixing both letters in the first coordinate of each block gives
a cover of size four. This does not preclude other induction arguments.

## S7 — General `D = 3` implies the three-petal sunflower conjecture

This rainbow reduction loses an exponential factor; the lossless base
comparison is now in [S9](RESULTS.md#s9--word-space-and-set-space-have-the-same-base).
Let `F` be a 3-sunflower-free
`k`-uniform set family, with `k ≥ 1`. Colour the ground set independently
and uniformly with `k` colours. Each set is rainbow with probability
`k!/k^k`, so some colouring keeps at least that fraction of `F`. A rainbow
set is the word listing its element of each colour. Three such words
forming a sunflower would give three distinct sets whose pairwise
intersections are exactly the elements in the constant coordinates.
Thus the rainbow word family is 3-free.

If `D = 3` works for words, this gives
`f(k,3) ≤ floor(3^k k^k/k!) + 1`, whose right-hand side is asymptotic
to `(3e)^k / sqrt(2πk)`. Coordinate-symbol pairs transfer any
set-space base to words without loss.
[OpenAI's fixed-base theorem](LITERATURE.md#upper-bounds) already gives
existence of a base, including in words; it does not give `D = 3` or
the displayed quantitative bound. Thus the reduction explains what is
at stake but does not show the sharp question is out of reach.

There is a concrete obstruction to extending the small-width trace
count using a bound `I_j ≤ C·2^j` on intersecting families. Appending a
fixed letter makes any 3-free family intersecting without introducing
a sunflower. Applied to [products](RESULTS.md#products) of the 12-word
width-three witness, this gives `I_(3t+1) ≥ 12^t`, which beats
`C·2^(3t+1)` for every fixed `C` and large enough `t`. A trace argument
at base three would need to use compatibility between classes, not
just their individual maxima.

## S8 — Small-width local search plateaus in word and set space

Multithreaded local search with random perturbation and greedy completion
(independently checking every triple) plateaued at small widths without
beating the structured constructions:

- **Word space (`r = 3`):** at `n = 4, m = 6`, unrestricted search reached 27
  and intersecting search reached 13; at `n = 5, m = 6`, unrestricted search
  reached 72 and intersecting search reached 36 (the best product base here
  remains `72^(1/5) ≈ 2.3522`).
- **Uniform set space (`r = 3`):** intersecting 5-uniform search over ground
  sizes `v = 9, …, 16` reached 42, 48, 58, 66, 72, 78, 78, and 66,
  respectively (`78^(1/4) ≈ 2.9718` for substitution, below `√10 ≈ 3.1623`);
  unrestricted 4-uniform search over `v = 10, …, 13` reached 31, 36, 37, and
  40, short of the 54-member doubled Abbott–Hanson seed.

Unstructured local search at small widths faces dense local optima well below
the recursive substitution threshold. By contrast, lifting the recursive
Abbott–Hanson–Sauer set construction into words directly achieves base `√10`
and refutes `D = 3` ([S8](RESULTS.md#s8--set-to-word-lifting-refutes-d--3-and-gives-base-at-least-10)).

## S9 — Intersecting seeds for substitution

Self-substitution of an intersecting `k`-uniform seed of size `h` gives
base `h^(1/(k−1))` by [S8](RESULTS.md#s8--set-to-word-lifting-refutes-d--3-and-gives-base-at-least-10).
To beat `√10` it needs `h > 10^((k−1)/2)`, i.e. at least 11, 32, or
101 members at widths three, four, or five.

**Width three: exact maximum 10, regardless of support.** Each point-link
is a graph of maximum degree two and matching number at most two, since a
three-edge star or matching would give a sunflower. Its components are
paths and cycles. A six-edge link must be two triangles; a five-edge link
must be a pentagon or a triangle plus a two-edge path. A member missing
the linked point must be a three-vertex cover of the link. The respective
numbers of such covers are zero, five, and three. This gives at most ten
members if any point has degree at least five. Otherwise, the point degrees
of a fixed member sum to at most twelve and count every member at least
once and the fixed member three times, again giving at most ten. The
projective-plane seed attains ten.

**Bounded search.** Ground sizes allow unused points. Every lower-bound
witness was checked on all pairs and triples.

| Width | Ground size | Best found | Upper-bound result |
| --- | --- | --- | --- |
| 3 | arbitrary | 10 | exact |
| 4 | 8 | 24 | UNSAT at 25; exact |
| 4 | 9 | 27 | UNSAT at 28; exact |
| 4 | 10 | 27 | UNSAT at 30; maximum 27–29 |
| 4 | 11, 12, 13, 14, 15, 16 | 27 each | unknown at 32 |
| 5 | 13 | 60 | unknown at 101; not an improvement on S8 |

[Search script](search_intersecting.py), from the repo root (SAT runs use
`python-sat==1.9.dev25`):

```sh
python programs/sunflower/search_intersecting.py 3
for v in {8..16}; do
  python programs/sunflower/search_intersecting.py 4 "$v" --rounds 250 --budget 800
done
python programs/sunflower/search_intersecting.py 4 10 --rounds 0 --target 31 --eager --budget 1600
python programs/sunflower/search_intersecting.py 5 13 --only-target --rounds 300 --budget 20
```

## S10 — R1.H2 is already proved: OpenAI's FixedBase.lean

[`R1.H2`](https://lefttosolve.com/api/problems/Erdos20.erdos_20.R1.H2)
asks for each `r ≥ 3` for one `D ≥ 1` such that every `r`-free family
in `[m]^n` has at most `D^n` words, uniformly in `m` and `n`.
This is exactly OpenAI's
[`OAI.Combinatorics.Sunflower.fixedBase_words`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L13-L17):
unfolding `WordFree`, `WordAdmissible`, `Admissible`, and `IsConstant`
in `Basic.lean` gives the step's hypothesis. Left to Solve
[records the step as reported solved elsewhere](https://lefttosolve.com/api/solved-elsewhere)
(2026-11-30). The remaining question is the sharp base: for three petals,
`√10` is a lower bound, not a matching upper bound.

- **Cap-set polynomial and slice-rank bounds:** over `[3]^n`, coordinate
  admissibility is exactly the zero-sum test over `𝔽₃`, giving a base
  below three. For `m ≥ 4` there is no injective encoding of the alphabet
  into `𝔽₃`. Over a larger field, fixing two distinct symbols leaves
  at most one third symbol with zero sum, but admissibility allows all
  `m − 2` other symbols. The direct slice-rank bound by the word
  dimension is `m^n`, not a bound uniform in `m`.
- **Standard spread bounds:** the [ALWZ/Rao approach](LITERATURE.md#barrier-to-keep-in-mind)
  leaves an order-`log n` factor in the base even for three petals, and the
  word–set transfer does not remove it.

## S11 — Orbit unions and mixed substitution

To beat `√10`, a width-`k` seed needs `h² > 10^k`, or `h² > 10^(k−1)`
if it is intersecting ([S8](RESULTS.md#s8--set-to-word-lifting-refutes-d--3-and-gives-base-at-least-10)).
[Axante et al.](https://arxiv.org/abs/2609.06175) bound width four by
83 overall and 27 intersecting, below the required 101 and 32. Their
three-petal recurrence gives a base of `(3 + √5)/2`, not an improvement
on Abbott–Hanson–Sauer. Starting their recurrence at the known width-four
bounds of 54 and 27 constructs 128 members at width five, including a
74-member intersecting subfamily. The newer
[span construction](https://arxiv.org/abs/2611.13495) is for **four** petals
and does not improve the three-petal base.

**Mixed substitution.** For a width-`a` outer seed of size `A`, put a copy
of a width-`b` intersecting inner seed of size `B` above every outer point.
For each outer member choose an inner member independently in every block
it uses. The width is `ab` and the number of members is `A·B^a`. In a
sunflower triple, the nonempty-block projections of the three pairwise
intersections are the corresponding intersections of the outer members,
because the inner seed is intersecting. These outer members therefore
coincide, by outer freeness and uniformity. The inner members then coincide
coordinate by coordinate. The result is intersecting exactly when the
outer seed is. A disjoint pair in the inner seed would not work for any
outer seed with two distinct members: use those two outer supports, use
identical choices on common blocks, and use the disjoint inner pair on each
exclusive block of the support used twice. The resulting three sets form a
sunflower.

Let `c = √10`. If `A ≤ c^a` and `B ≤ c^(b−1)`, then `A·B^a ≤ c^(ab)`;
for intersecting outer seeds the stronger `A ≤ c^(a−1)` gives
`A·B^a ≤ c^(ab−1)`. Thus even repeated substitutions of the known sizes
cannot improve the base. Numerically, of the width-three and width-four
intersecting seeds (10 and 27) and the unrestricted seeds (6, 20 and 54
at widths two, three and four), the best one-step intersecting composition
is `10·10³ = 10000` at width nine (exactly `√10`), and the best
composition with a nonintersecting outer seed is `20·10³ = 20000` at width
nine (base `3.005330`). Disjoint-support Cartesian products also preserve
these bounds: widths add, sizes multiply, and the result is intersecting
exactly when at least one factor is.

At width six, a triangle as the outer seed gives an intersecting family of
`3·10² = 300` on 18 points, with base `300^(1/5) ≈ 3.12913`; doubling it
on disjoint supports gives 600 unrestricted. Neither reaches the thresholds
below. The 300-member family cannot be extended by adding even one set,
including on a larger ground set. In each of its three six-point blocks
the ten projective triples have
exactly one of each complementary pair, and each point pair is missed by
two triples. So a slice hitting all ten needs at least three points, and
a three-point slice hits all ten exactly when it is one of the ten triples.
Any new set meeting every member in each of the three two-block products
would need a hitting slice in at least two blocks. At width six that uses
the entire set and forces it to be a member already.

**Orbit search.** [Per-instance results](orbit_results.csv) give verified
lower bounds and computed upper bounds on the best size for each group,
support bound and intersecting flag. The best witnesses were:

| Width | Mode | Best found | Ground and action | Needed |
| --- | --- | --- | --- | --- |
| 5 | All | 120 | 18 or 19, diagonal projective | 317 |
| 5 | Intersecting | 75 | 15, 16 or 17, a 15-cycle | 101 |
| 6 | All | 326 | 19, independent five-cycles | 1001 |
| 6 | Intersecting | 300 | 18–21, projective wreath and others | 317 |

Of 382 configuration/mode pairs, 324 reached an optimum and 346 excluded
their target by an upper bound. A blank means no result before
the external time limit. Each variable selects an entire orbit with
its size as the objective weight. A disjoint pair (intersecting mode only)
or a sunflower triple forbids selecting all the orbits containing its members.
Mapping one member to its orbit representative by a group element suffices
to enumerate these conflicts. Link-size inequalities use the width-two,
width-three and width-four upper bounds of 6, 20 and 83 (and 2 for width
one). An independent set-based checker tests every pair where needed
and every triple in each returned witness.

`cyclic` and `product-a` are regular translation actions; `agl` and
`psl` are the affine-line and projective-line actions of
`AGL(1,q)` and `PSL(2,q)`. `ahs` permutes the three triples of the
27-member seed and independently permutes points in each triple.
`projective` acts diagonally by the ten-triple seed's automorphism group
on six-point blocks. The `-wreath` actions also permute the blocks, with
independent within-block actions; `c5` restricts the within-block action
to a five-cycle. The `c5-product` action does not permute the blocks.
Each action fixes the last `fixed` points individually.

To reproduce one row, run from the repo root with OR-Tools 9.15.6755:

```sh
timeout 105s python programs/sunflower/search_orbits.py 6 18 projective-wreath --fixed 0 --seconds 30
python -m unittest discover -s programs/sunflower
```

Use the width, ground, group and fixed columns to repeat any row. The
intersecting runs for `projective-c5-product` at 20 and 21 points used
`--mode intersecting` with their own 105-second limit. The 30-second
CP-SAT limit is per mode; time-limited incumbents and bounds may vary
across machines. These bounds concern only the specified orbit unions
and do not bound unrestricted families on the same ground sets.

## S12 — Independent trace caps do not exclude the seed targets

The [cross-trace bound](RESULTS.md#s12--upper-bounds-for-highly-intersecting-seeds)
excludes 2-intersecting width-five and 3-intersecting width-six seeds at
the targets 101 and 317. This does not extend to ordinary pairwise
intersection: along the same missing-triple edges the outside
intersection can drop below two, so the cross-2 restriction no longer
applies.

In particular the relaxation that caps each exact trace independently,
even with link-size caps inside the anchor, still admits oversized
numerical profiles. At width five it allows 27 members in each singleton
trace plus the anchor (136); at width six it allows 27 in each pair trace
plus the anchor (406). These are profiles, not sunflower-free witnesses:
the relaxation does not check compatibility among residues of different
traces. No general bound excluding 317/101 at width five or 1001/317 at
width six resulted from this approach.

## S13 — Neighbourhood search and finite-plane seeds

[The CP-SAT search](search_lns.py) alternates freeing random members and freeing
all members incident to randomly chosen points. It screens every set of the
given width against the fixed members, then optimizes over a sample of the
eligible sets plus the freed members. The model forbids a disjoint pair
(intersecting mode only) or a sunflower triple. Every reported witness was
checked on all relevant pairs and all triples.

| Width | Ground size | Mode | Starting family (size) | Best found | Needed |
| --- | --- | --- | --- | --- | --- |
| 5 | 17, 21 | Intersecting | S11 cyclic (75) | 75 | 101 |
| 5 | 23 | Intersecting | Axante recurrence (74) | 74 | 101 |
| 5 | 19 | All | Product (120) | 125 | 317 |
| 5 | 21 | All | Product (120) | 120 | 317 |
| 6 | 20, 24 | Intersecting | Triangle substitution (300) | 300 | 317 |
| 6 | 24 | All | Triangle substitution (300) | 301 | 1001 |
| 6 | 36 | All | Doubled triangle substitution (600) | 600 | 1001 |

The width-five product starts with a doubled projective triple family times
a doubled triangle. Its 125-member modification improves that starting seed
on 19 points, not the unrestricted baseline of 128 from S11. At width six,
one can obtain 301 by adjoining a single disjoint six-set to the intersecting
seed. Screening all six-sets at 36 points was much slower; the table records
two completed neighbourhoods there. These searches give no global upper bounds.

**A local obstruction.** Any new six-set is disjoint from at least ten
of the 300 triangle-substitution members, even with extra ground points.
Sort its three block slices by size. If two have size at least three, the
sizes are `0,3,3`; at least one triple is not in the projective seed and misses
a seed triple, yielding at least ten disjoint members with the empty slice.
If just one slice has size at least three, the other two have sizes at most
one and two, respectively. They miss at least five and two projective triples,
giving at least ten disjoint members. If all slices have size at most two,
each misses at least two triples, giving at least twelve disjoint members.
Thus deleting at most nine members cannot introduce any new six-set in
intersecting mode. [Triangle.lean](Triangle.lean) checks the slice counts
and the resulting bound `ten_disjoint_triangle_choices`. For the doubled
seed, a new set has a disjoint member in each copy, so adding it without
deletions creates an empty-core sunflower.

[The algebraic search](search_algebraic.py) optimizes over explicit width-five
pools, with exact values where CP-SAT reports `OPTIMAL`.

| Candidate pool | Ground size | All (target 317) | Intersecting (target 101) |
| --- | --- | --- | --- |
| Lines of PG(2,4) | 21 | 6 (optimal) | 6 (optimal) |
| Lines of AG(2,5) | 25 | 6 (optimal) | 5 (optimal) |
| Graphs of degree ≤2 over F₅ | 25 | 18 (feasible) | 11 (optimal) |

In PG(2,4) every line meets each of the others; no two can meet it at the
same point without forming a sunflower. Its five points therefore give the
cap of six, attained by the lines dual to a hyperoval. In AG(2,5), parallel
triples as well as concurrent triples are sunflowers. In the quadratic
pool, holding the quadratic and linear coefficients fixed gives five
pairwise disjoint constant shifts, so at most two can be used (one in
intersecting mode). This caps even a larger solver incumbent at 50 (25).

**Reproduction.** From the repo root, with OR-Tools 9.15.6755:

```sh
lns() { python programs/sunflower/search_lns.py "$@"; }
lns 5 17 cyclic --mode intersecting --random-seed 11
lns 5 21 cyclic --mode intersecting --random-seed 12
lns 5 23 axante --mode intersecting --random-seed 13
lns 5 19 product --mode all --random-seed 21 --witness
lns 5 21 product --mode all --random-seed 22
lns 6 20 triangle --mode intersecting --random-seed 31
lns 6 24 triangle --mode intersecting --random-seed 32
lns 6 24 triangle --mode all --random-seed 41
lns 6 36 double-triangle --mode all --random-seed 42 --rounds 2
lns 6 20 triangle --mode intersecting --random-seed 33 --rounds 120 --pool 300 --budget .25
lns 5 19 product --mode all --random-seed 21 --rounds 180 --pool 220
python programs/sunflower/search_algebraic.py
python -m unittest discover -s programs/sunflower
```

The last two LNS runs with a larger pool returned 300 and 120, respectively.
To check the local obstruction against Mathlib in an existing
`formal-conjectures` checkout:

```sh
proofs="$PWD/programs/sunflower"
build="$(mktemp -d)"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true --root="$proofs" -o "$build/Lift.olean" "$proofs/Lift.lean"
LEAN_PATH="$build" lake env lean -DwarningAsError=true "$proofs/Triangle.lean"
```

## Scope notes

[S1](RESULTS.md#s1--the-three-petal-spread-constant-must-be-at-least-four)
excludes `r ≤ 3` at `k = 3`. Excluding all `r ≤ 3` does not refute `R2.H2`,
which asks for some positive integer threshold.
