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
