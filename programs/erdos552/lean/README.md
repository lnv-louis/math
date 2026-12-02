# Ramsey–minimum-degree equivalence

[RamseyStar.lean](RamseyStar.lean) defines the Ramsey number as the
least order forcing a four-cycle or a complement star. It proves
that this order exists and that it exceeds `N` exactly when some
four-cycle-free graph on `Fin N` has every degree at least `N - n`
for a positive leaf count `n`. It also proves the rounded-order
gap bound (for a natural-number offset) and the loss of at most
one degree on passing to the preceding order.

From this directory, with Elan installed:

    MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
    lake exe cache get Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Combinatorics.SimpleGraph.Maps Mathlib.Data.Nat.Find Mathlib.Data.Nat.Sqrt
    lake build

If the native cache executable cannot run, build `+Cache.Main` with
Lake and replace `lake exe cache` with
`lake env lean --run .lake/packages/mathlib/Cache/Main.lean`.
