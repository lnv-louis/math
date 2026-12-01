# Graveyard

## F1 — one fixed union partner

**Failed claim.** In the residual case with a triple, no nonempty row of size
one or two, and more than twice as many rows as active occurrence profiles,
there is a point `i` and a row `S` containing `i` for which `X ↦ X ∪ S`
is injective on the rows avoiding `i`.

**Why it fails.** Take complements of the empty set, all singletons, and all
edges of a five-cycle. Every possible fixed partner loses at least one
neighbor of `i` in the complement calculation, forcing a collision. Lean
checks these collisions and the finite witness's properties; the search found
156 labeled failures in the specified five-point census. See the
[proof and commands](RESULTS.md).

**Scope.** This is not a counterexample to Frankl: each point appears in eight
of eleven rows. It also has an inclusion matching at point 0, so it does not
refute F2. Do not retry F1 without a hypothesis that excludes this obstruction
or a map that is not a fixed-row union.

## F2 — inclusion matching

**Failed claim.** In every union-closed family with nonempty support, some
point admits a matching from all avoiding rows to distinct containing
supersets.

**Why it fails.** Take the nonempty unions of edges of a cycle of length at
least five. For a point `i` with neighbors `a,b`, the remaining vertices
`R` form a path of at least two vertices. Each of `a,b` attaches to that
path, so `R` with any subset of `{a,b}` adjoined gives four avoiding rows.
Any containing superset of one of them contains `R` and at least one of
`a,b` (otherwise `i` is isolated), leaving only three possible targets.

**Scope.** This is not a Frankl counterexample: in the five-point witness,
each point occurs in 10 of 16 rows. Requiring a maximum-frequency point can
fail even when a less frequent point admits a matching. We make no novelty
claim. See the [proof, certificates, and commands](RESULTS.md#f2--hall-obstruction-for-inclusion-matching).

## F3 — global-coupling gain substitution

**Failed claim.** Substituting an inverse-multiplicity global coupling gain
`H(ν_*) − H(ν₀)` (or Jiang's explicit lower bound `V / (16 ln N)`) into the
coordinatewise entropy mixture `w₀ H(ν₀) + w₄ H(Z₄) ≥ ((1 − p) / m) ln N`
via `H(ν_*) ≤ ln N` yields a size-independent constant improvement over `c₀`.

**Why it fails.** Three obstructions apply:

1. *Dominance by the independent gap:* Since `H(ν) ≤ ln N` for every
   distribution `ν` on `F`, `H(ν) − H(ν₀) ≤ ln N − H(ν₀)`. Using `H(ν_*) ≤ ln N`
   can never beat directly lower-bounding the independent union entropy gap
   `ln N − H(ν₀)`.
2. *Chain obstruction:* On the `N`-element chain `C_N`, `r(A_k) = 2k + 1` and
   `ln N − H(ν₀) < ln 2` for all `N ≥ 1` (converging to `ln 2 − 1/2 ≈ 0.19315`),
   so `(H(ν) − H(ν₀)) / ln N < ln 2 / ln N → 0` for every coupling `ν`. This
   kills any unconditional constant-fraction gain bound.
3. *Product-tensorization obstruction:* On the Boolean cube `P(Fin n)`
   (`N = 2^n`, max frequency `p = 1/2`), `r(S) = 3^|S|` and the double-centered
   log-multiplicity variance is `V = (n / 16) (ln 3)²`, so Jiang's frequency
   correction `V / (16 ln² N) = (ln 3)² / (256 n ln² 2) = O(1/n) → 0` even at
   `p = 1/2` (and more generally `V / ln² N = O(1/k)` on any `k`-fold product
   `F₀^k`).

**Scope.** These obstructions do not refute Frankl's conjecture or rule out
coupling arguments in general. Chains have `p = 1 − 1/N → 1`, so a
frequency-dependent lower bound `(ln N − H(ν₀)) / ln N ≥ c(p)` for small `p`
remains open (constrained for `p ∈ [1/2, 1)` by `P([n]) + C_K` to at most
`4(1 − p)² (1 − h(1/4) / ln 2)`). A genuinely global coupling can still help if
it enters the entropy-growth lower bound directly rather than only via
`H(ν_*) ≤ ln N`. See the [proof and commands](RESULTS.md#f3--obstructions-to-global-coupling-gain-substitution).

## F4 — unweighted linear size tests

**Failed strategy.** Maximize `t E|X ∪ Y| − ln E exp(t |X|)` over `t ≥ 0`
to certify an entropy gap of order `ln |F|` uniformly near half frequency.

**Why it fails.** Duplicating one coordinate of a Boolean cube many times
leaves the entropy gap and max frequency unchanged but caps the optimized
certificate at `O(1)`. Removing duplicates is not enough for a bound that
extends uniformly to frequencies just above `1/2`: adjoin a chain of `n²`
rows above an `n`-cube, with one new coordinate per step. All coordinate
profiles are distinct, and the last row alone forces every profitable tilt
to use `t = O(1/n)`. See the
[proof](RESULTS.md#f4--an-independent-entropy-gap-from-size-moments).

**Scope.** The second construction has `p > 1/2`, so it does not rule out
unweighted tests on separating families at or below `1/2`. The
[fiber-corrected trace test](RESULTS.md#f4--fiber-corrected-trace-tests)
recovers the leading-order gap in both examples.

## F4 — Cube normalization on a fixed sparse trace

Retain two copies of each of `r` independent axes in a Boolean cube with
`n > r` axes. Every retained coordinate has frequency `1/2`, and the
fiber size is constantly `2^(n−r)`. Even optimizing all signed weights,
the full-cube certificate is `r(ln 2 − 2h(3/4)) < 0`; the exact-support
certificate is `r(ln 2 − h(3/4)) > 0`.

This rules out relying on the full-cube normalization for a given sparse
trace, not the existence of another useful trace. Dropping the redundant
copies also fixes this example. See the
[checked calculation](RESULTS.md#f4--sparse-and-non-injective-traces).

## F4 — Universal good traces

Existence under only union closure and the global half-frequency bound
is not an auxiliary consequence of the trace certificate: it would imply
the new unconditional lower bound `p ≥ 1 − (481/500)φ ≈ 0.4054513`.
If the half-frequency restriction is imposed only on the selected
coordinates, large chains refute existence. The universal claim with
the global restriction is neither proved nor refuted, and the criterion
still applies to any family with a good trace.
[Result](RESULTS.md#f4--existence-of-good-traces).

## F6 — Constant-fiber trace certificates

Killed: the full-cube trace certificate with constant fiber sizes,
including injective traces, never improves on Chase–Lovett for
`p ≥ 1 − 1/φ`. Boppana's inequality makes its union-side bound at least
`φ(1 − p)` times the input subadditivity bound. Any useful trace needs
`L_Z < φ(1 − p) L_X`. F7 extends this obstruction to realized-support
normalization and trace-measurable product-moment scores.
[Result](RESULTS.md#f6--trace-certificates-against-input-subadditivity).

## F7 — Trace-measurable certificates without lighter fibers

Changing the score or the normalization cannot beat Chase–Lovett on a
trace with `L_Z ≥ φ(1 − p) L_X`. Even the unrestricted optimum is
`H(T(Z)) + L_Z`: it only sees the law made uniform within each fiber.
This rules out constant fibers in the Chase–Lovett range, but does not
rule out nonconstant fibers in general or scores that vary within fibers.
[Result](RESULTS.md#f7--trace-measurable-certificates).

## F8 — Small nonworsening row deletions

**Failed claim.** Every sufficiently near-half family admits a proper
union-closed subfamily with nonempty support and no larger peak frequency
after deleting a bounded or sublinear number of rows.

**Why it fails.** Keep the empty set and every set of size at least three
in a Boolean cube. The peak tends to half from above, but a nonworsening
deletion costs at least `(1/4 − o(1))` of the rows. Deleting only rows
individually removable in the original family cannot work at all for
width at least six. [Proof and checks](RESULTS.md#f8--closure-preserving-row-deletion).

**Scope.** The obstructions are full-support and separating, have no
singleton or pair, and can have odd size. They lie above half; they do
not preclude deleting a large fraction of rows or a reduction tailored
to strict counterexamples.

## F9 — Scaling the half-frequency census

**Failed approach.** Extend the F5 branch-and-bound census to seven
profiles.

**Why it fails.** Random probes of the search tree after fixing the top
rows estimate between `5·10^5` and `5·10^13` nodes per branch. The SAT
encoding with transposition symmetry breaking settles seven points
instead. At eight points the same
encoding (18,432 variables, 309,253 clauses) did not finish in 16
minutes of single-core CaDiCaL.

**Scope.** This is a compute limit, not a mathematical obstruction. The
half bound alone is known on up to twelve points.
[F10](RESULTS.md#f10--half-frequency-rigidity-through-eight-profiles)
closes eight points with small-row clauses and cubes.

## F10 — Symmetry breaking for the census

**Failed approach.** Speed up the F9 census with lex-leader clauses for
more point permutations, or solve eight points as one formula.

**Why it fails.** At seven points Kissat solves the F9 formula in 17
seconds and the formula with small-row clauses in 4.8 seconds. Adding
lex-leader clauses for the 70 three-cycles gives 4.9 seconds. Adding the
1,309 permutations of cycle type up to five points gives 39 seconds. The
cost is counting, not symmetry: the small-row clauses replace counting by
clauses, and extra symmetry clauses only add size. Even with small-row
clauses, the single eight-point formula ran 12 minutes without finishing.
The cube with no pair rows ran 6 minutes before it was split by
triples.

**Scope.** Rows of size one and two now reduce or become clauses. Families
whose smallest nonempty row has three points carry almost all the work.
At nine points they need a structural lemma, not more symmetry clauses.

## F11 — Choosing a pair slice from endpoint balance alone

**Failed approach.** Use the F10 pairing and half frequencies at the two
endpoints to conclude that one of their avoiding slices is at most half
everywhere.

**Why it fails.** Take all subsets `X` of `{c,d}`, both alone and
adjoined to `{a,b}). Include `X ∪ {a}` when `c ∈ X` and
`X ∪ {b}` when `d ∈ X`. The 12 rows are union-closed, the endpoints
occur in six rows each, and subtracting the pair preserves membership.
Nevertheless `c` occurs in four of the six rows avoiding `b`, and
`d` occurs in four of the six rows avoiding `a`.

**Scope.** This family has `c,d` each in seven of 12 rows; it does not
disprove the slice choice under the global half-frequency hypothesis.
[F11](RESULTS.md#f11--pair-row-induction-and-small-row-covers) gives the
crossed overloads a minimum-profile counterexample would have to satisfy.

## F12 — Flat cube-and-conquer at nine profiles

**Failed approach.** Extend the eight-profile first-small-row split to
nine profiles, adding F11's crossed-overload constraints and one more
layer for quadruple rows.

**Why it fails.** Eight long-running triple cubes occupied every worker
at the initial cutoff, leaving 194 of 247 cubes untouched. A 300-second
solve cap let the second sweep certify 27 more cubes, but the combined
search still had 102 solve timeouts, three proof-check timeouts, and 70
cubes not attempted. A solve cap does not bound proof-checking time.

**Scope.** [F12](RESULTS.md#f12--partial-nine-profile-sat-census) certifies
72 cubes, including the entire case with no nonempty row of size at most
four, but neither settles nine profiles nor rules out crossed overloads.
Cap each initial solve so a few hard cubes cannot starve the queue, and
leave time for checking the resulting proofs.

## F13 — Subtracting a lone triple row

**Failed approach.** Extend the F10 lemma `Y ↦ Y \ p` from pair rows to
a three-point row `p`, or find weights on `p` that make every trace
family nonnegative in the
[tight-trace lemma](RESULTS.md#f13--tight-traces-and-three-more-nine-profile-cubes).

**Why it fails.** For a row `p` of size `k`, let `n_j` count the rows
meeting `p` in `j` points. Half frequency on `p` gives
`Σ_j (2j − k) n_j ≤ 0`, and `X ↦ X ∪ p` gives `n_0 ≤ n_k`. For
`k = 1, 2` these force `n_0 = n_k`, hence the subtraction. For `k = 3`
they give only `3(n_3 − n_0) ≤ n_1 − n_2`. The trace family
`{∅, {a}, p}` has value `2w_a − w(p)`; over the three points of `p`
these values sum to `−w(p)`, which is negative for `w ≠ 0`, so no
nonzero weights on `p` make every trace family nonnegative.

**Witness.** [check_triple_obstruction.py](check_triple_obstruction.py)
builds 35 rows on 12 points: union-closed, containing `∅` and
`p = {a,b,c}`, with no singleton or pair row. Each of `a, b, c` lies in
17 rows, `(n_0,…,n_3) = (8,12,6,9)`, and a row `Y ⊇ p` of size 11 has
`Y \ p ∉ F`.

**Scope.** The witness is not separating, and its other nine points lie
in 21 or 22 of the 35 rows, so it is not a counterexample to rigidity or
to Frankl. It shows that no argument from these hypotheses alone (union
closure, the row `p`, no singleton or pair row, and the half bound at the
three points of `p`) proves `Y \ p ∈ F` or refutes a cube. Propagation
forces one triple row in 66 of the 70 remaining triple cubes and two
triples sharing a pair in the other four (`c041`, `c047`, `c068`,
`c070`). Two triples in a four-set have no certificate with weights in
`{0,…,3}`; three triples in a four-set have one (`w = 1`). A reduction
for triple cubes must use points outside the row.
