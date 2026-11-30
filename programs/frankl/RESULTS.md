# Why one fixed union partner is not enough

For an element `i` of a union-closed family `F`, write `F−` for the rows
avoiding `i` and `F+` for those containing it. If some `S ∈ F+` makes
`X ↦ X ∪ S` injective on `F−`, union closure puts every image in `F+`.
Thus `|F−| ≤ |F+|`, which is the desired half bound for `i`.

## Proof of the obstruction

Work on the five points 0 through 4. Let `C` consist of the empty set, the
five singletons, and the edges of the cycle `0–1–3–4–2–0`. Let `F`
consist of their complements. Intersections of distinct cycle edges have
size at most one, so `C` is intersection-closed and `F` is union-closed.
The rows in `F` have sizes three, four, and five. They separate the five
points because complements of singletons distinguish every pair. Each
point is absent from exactly three rows, corresponding to its singleton
and its two incident edges. Hence each occurs eight times among the eleven
rows; this is an obstruction to the method, not to Frankl's conjecture.

For any `S ∈ F+`, let `T` be its complement, so `i ∉ T`. In complements,
union with `S` becomes intersection with `T`. The two neighbors of `i`
are not adjacent in the cycle, so no row `T ∈ C` can contain both. If `j`
is the missing neighbor, the two distinct members `{i}` and `{i,j}` both
intersect `T` in the empty set. Their complements are the required collision.
The same argument applies to cycles of every length at least five.

More generally, when all rows of `C` have size at most two and `{i} ∈ C`,
intersection with a set `T` avoiding `i` is injective on the rows of `C`
containing `i` **if and only if** `T` contains every `j ≠ i` for which
`{i,j} ∈ C`. Necessity is the same collision. For sufficiency, the
intersection retains every element other than `i` of each row in the
fiber, so adjoining `i` recovers the original row.

The witness also has no transposition preserving the family (checked in
Lean), so no block partition with fewer than five blocks gives full within-block
permutation invariance.

## Checks and limits

- [FixedRow.lean](FixedRow.lean) proves the sufficient pairing rule and the
  complement characterization, and kernel-checks the five-point witness
  and its collisions using `decide`. The broader cycle argument above
  is a plain-math argument, not a separate Lean theorem.
- [search_fixed_row.py](search_fixed_row.py) exhausts labeled families on
  `n = 1,…,5` with full support, separation, and no members of size one or
  two. This is exhaustive in that range because a full-support union-closed
  family contains the full set and the script tries every permitted selection
  of its other rows. The search found 8,498 eligible families on five points;
  156 had no fixed-row injection, all with a triple and more than ten rows.
  The first witness is smallest by row count within the census, not a claim
  of minimality without those restrictions.
- With bit `i` representing point `i`, the same witness admits the inclusion
  matching `26 → 27, 28 → 29, 30 → 31` at point 0. So requiring matching
  instead of a single union partner is a genuinely different attack.

From the repository root, run:

```sh
python3 programs/frankl/search_fixed_row.py
proof="$PWD/programs/frankl/FixedRow.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

The Lean command uses a Mathlib-enabled Lake workspace, tested with Lean
4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
