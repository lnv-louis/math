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

## The coset-prefix block construction can backtrack

At rotation order six, order the inverse classes as `s₀, r³, s₁`,
where `s₁ = r s₀`. The first two generate an order-four subgroup
`H`. A Hamiltonian path in an `H`-coset that keeps the two
`⟨s₀⟩`-cosets contiguous must use two reflection edges and one
rotation edge, so its endpoints have the same layer. The three
`H`-cosets are indexed by rotation exponent modulo three. An
`s₁` join changes the index by `+1` from a rotation vertex and
by `−1` from a reflection vertex, and flips the layer. Thus the
second join necessarily returns to the first coset. No Hamiltonian
path meets the exact nested block conditions for this ordering.
This obstructs G5's direct extension, not fair traversal; G1's
profile method need not realize exact block counts.
