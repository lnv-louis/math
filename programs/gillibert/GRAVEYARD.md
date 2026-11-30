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

## Repairing the inside of the old cosets is not enough

At rotation order `2q` with `q≥8`, let the colors be `s₀, r^q, s₁`
where `s₁=r s₀`. The subgroup `H=⟨s₀,r^q⟩` has order four, and its
left cosets are indexed modulo `q). Suppose a Hamiltonian path
keeps every `H)-coset in a single block, even without requiring
the `⟨s₀⟩`-cosets to be contiguous. The joins are `s₁)-edges;
each flips layer and changes the coset index by `+1` or `−1`,
according to its starting layer. The direction cannot change
without revisiting a coset. So each interior block must have
opposite-layer endpoints.

Within an `H`-coset, only `s₀` changes layer, so an interior block
must use an odd number of `s₀`-edges. There are only two such edges
in each block, so it uses exactly one. Each end block uses at most
two. Thus there are at most `q+2` edges of color `s₀`, strictly
below its uniform target `(4q−1)/3`. This rules out repairing the
prefix criterion by changing only the internal paths in these
blocks. G8 instead mixes two different coset partitions.

## Arithmetic progressions of squares do not close up

For G9, squares placed at one or two arithmetic progressions
`{jd}` or `{jd} ∪ {e+jd}` never gave a single Hamiltonian cycle with
`(2m−1)/3` spokes, for any `m < 70` with `k² ≡ −1`. Randomly placed
squares succeeded at once for every `31 ≤ m < 2000`. A uniform proof
for odd `m` needs a less regular pattern.

## Integral rank feasibility does not force a directed path

In `Z/4Z` with directed labels `+1,+2`, the vector `(2,1)`
has total three and satisfies the two singleton rank bounds,
`x₁ ≤ 3` and `x₂ ≤ 2`. But its total displacement is
`2·1 + 1·2 = 0 mod 4`, so a walk with that profile would end
where it started. The rank bounds characterize the convex hull,
not the set of directed profiles. This does not rule out the
undirected integral claim: the path `0,1,3,2` realizes the same
color counts using a step of `−1`.
