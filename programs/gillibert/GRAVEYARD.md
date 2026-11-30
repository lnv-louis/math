# Graveyard

## One orbit of one seed path is not enough

Let a vertex-transitive graph have `n` vertices, degree `d`, and a
proper nonempty edge orbit of degree `d_i`. The orbit contains `n d_i / 2`
edges, so a single seed path averaged under all automorphisms would have to
use exactly `(n - 1) d_i / d` edges from that orbit. If `d` and `n - 1`
are coprime, this is not an integer. In particular, this shortcut cannot
work in a non-edge-transitive cubic graph with `n ≠ 1 (mod 3)`.
This obstructs only the single-seed method, not fair traversal.

## Connectivity alone does not give unit differences

At rotation order six, the reflection exponents `{0,2,3}` generate
the group: the differences `2,3` generate the rotations. But zero has
no partner at unit difference, so no G3 permutation exists. This is an
obstruction to the pairing criterion, not to fair traversal.
