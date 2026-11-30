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
