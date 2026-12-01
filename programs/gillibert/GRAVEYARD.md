# Graveyard

## An A4 matching cannot saturate its rank bound

Use the two undirected colors of `a = (123)` and `b = (12)(34)`
on `A₄`. The `a`-edges are four triangles, the left cosets of
`⟨a⟩`, indexed by the image of 4. Each triangle has exactly one
`b)-edge to each of the other three triangles: if `x(4)` is
fixed, `x b(4)` ranges over the other three images as `x` ranges
over the coset. Thus the six edges of the `b`-matching project
bijectively to the edges of `K₄`.

The natural subgroup-rank bound allows the profile
`(x_a,x_b) = (5,6)`: the singleton ranks are 8 and 6 and the
total is 11. But a Hamiltonian path using all six matching edges
would project to a trail traversing every edge of `K₄` once
after dropping within-triangle steps. That is impossible because
all four vertices have odd degree. Every path uses at most five
`b`-edges, so the profile lies outside even the real convex hull.
Allowing inverse steps therefore does not rescue G10's exact
polytope on arbitrary groups. The fair target uses only `11/3`
matching edges; G11 balances it using counts 3 and 4.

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

## Splitting generating sets does not reach a general argument

The G12 splitting reduction removes every generating set that is the
disjoint union of two generating sets. It never removes a minimal
generating set, for example a transposition with an `n`-cycle in `Sₙ`,
or two elements generating `SL(2,3)`. A three-part version, with three
blocks whose pairwise unions generate, is also covered by the Lean
lemma (`m = 2`). On `SmallGroup(32,22)` it only lowers the unsplit
orbits from 3590 to 3128, and on `S₄` from 264 to 195, so it does not
shrink the problem to a family with a uniform construction. A general
argument for non-Iwasawa groups still needs fair traversals of
Cayley graphs with few generators, where already the Hamiltonian-path
question is open in general.

## Uniform path sampling stalls on dense orbital graphs

Mixing uniformly random Hamiltonian paths fails on dense graphs with
several edge orbits: on a Cayley graph of `SmallGroup(36,9)` with 10 edge
orbits it found no family in 65 seconds, and an exact search on a degree-37
orbital graph of order 44 with 3 edge orbits ran for over ten minutes.
Random paths have nearly the same color profile, so their hull misses the
target. Paths of subgraphs that keep each edge orbit with its own random
density spread the profiles and found families for both graphs at once.

## An essential orbit blocks uniform orbital covers

Fix a transitive group of automorphisms. If deleting one of its edge
orbits disconnects the graph, every connected spanning union of its
orbits contains that orbit. A positive weighted cover by such unions
cannot cover any other edge as often unless every union in the cover
contains every edge. This rules out a cover by proper orbital subgraphs
for that action, not fair traversal or covers using other subgraphs.
When no orbit is essential, deleting each orbit in turn gives a
uniform cover. The distinction reduces the census without pruning a
potential counterexample.

## A mixed cyclic prefix can miss dicyclic cosets

In `Dic_n` for `n ≥ 3`, take the colors of `y` and the rotation
`r` generating the cyclic index-two subgroup. The power path
`1,y,y²,y³` through `H = ⟨y⟩` ends at `p = y³`.
Adding `r` by the G10 stride `pr` only reaches two left cosets:
`(pr)² = y² ∈ H` and `pr ∉ H`. There are `n` cosets, so that
path cannot extend by repeated strides. [G15](DICYCLIC.md) uses
cyclic strides only for prefixes within a single layer of generators;
its mixed paths use a separate Hamiltonian path on the coset indices.

## Central quotients need not supply a spanning cycle lift

For the order-27 Heisenberg group generated by the two elementary
unitriangular matrices and their inverses, the quotient by the center
is `C₃ □ C₃`. Every quotient Hamiltonian cycle has zero voltage, so
its full lift is three disjoint cycles of length nine. Choosing a
different quotient Hamiltonian cycle cannot fix this. The graph has
a fair traversal, so the obstruction is to lifting by repetition,
not to fairness or to constructions that splice lifts.

The same group with the two positive generators also defeats G10's
directed rank-polytope description: the rank-feasible profile `(18,8)`
would force cyclically repeated coset blocks and a return after
three joins. The undirected graph attains this profile using inverses.
See [G16](NILPOTENT.md) for both obstructions and the fair certificate.

## Two-color covers omit central colors

On a Heisenberg group of odd prime-cube order, a connected spanning
two-color Cayley subgraph must use colors with independent images in
the central quotient. Such subgraphs cannot cover any central color.
Also each such subgraph contains at most one color projecting onto
a given line. If more than half of the colors project onto that
line, equal positive coverage by these subgraphs is impossible:
each covers no more line colors than other colors, even with
multiplicities. [G17](HEISENBERG.md) instead mixes paths using
abelian blocks with the two-color paths.

## An essential deletion need not leave abelian blocks at order 81

In `H_3 × C_3` take the four colors of `u,v,uv,a`, with `u,v`
the standard Heisenberg generators and `a` the product of `u`
with a generator of the extra factor. The only essential deletion is
`a`, and the inside group is nonabelian. Its directed rank-feasible
profile `(18,8,0)` is impossible by G16's stride obstruction.
Moreover no pair consisting of `a` and one inside color generates
the whole group. This blocks both ingredients of the direct G17
mixing recipe, not fairness; [G18](PRIME_FOURTH.md) gives the
coordinates, computational check, and the separate three-color proof.
[G19](PRIME_FOURTH_CLASS_TWO.md) resolves this example directly (14-path
fair traversal with deletion-lift weights `9, 9, 9, 10`) and proves
fairness for all prime-fourth groups of nilpotency class at most two.

## Parabolic coset lifting assumes central commutators (class two)

The class-two splice of [G19](PRIME_FOURTH_CLASS_TWO.md) does not
apply directly in maximal class. [G20](PRIME_FOURTH_MAXIMAL.md)
uses it on the quotient by the center if the inside subgroup
contains the center, and uses quadratic sweeps otherwise.

In G20's quadratic coordinates, for `p=5` and `b=τ=0`, no
fixed sign pattern with all positive `c)-steps gives a nonzero
stride in every phase. Complementing signs negates the stride,
so consider at most two flipped phases. With zero flips the
stride vanishes everywhere; one flip gives a square with a
root; two flips give a quadratic with square discriminant since
`-1` is square in `F_5`. The signed-`c) certificate succeeds.

## One inside displacement cannot span a rank-two defect

In the class-two order-`p⁵` group `(F_p² × F_p²) ⋊ C_p`
with conjugation `(h,w) ↦ (h,w+h)`, take the two inside basis
colors and the outside color. Reusing one inside path and its
reverse reaches at most `p²` of the `p³` left cosets, even
with arbitrary signs on the joins: the central shifts stay in
one line. Checked exhaustively for this lifting rule at order
243. [G21](CLASS_TWO.md) repairs the lift by varying inside
endpoints at fixed profile; this is not a counterexample to
fair traversal.

## Fixed sign pairing can give zero central drift at index `p³`

In [G22's outside-line coordinates](PRIME_FIFTH_HIGHER_CLASS.md#a-line-outside-an-abelian-maximal-subgroup-of-exponent-p²),
take `p≥5) and the elementary abelian variant of `A`. With a
fixed sign pairing `ε=eη` and `α=e+r≠0`, the positive-increment
sum is zero in all of `A`. In the drift coordinates, the
negative transition adds `e` in the first adjusted coordinate
and an affine function of its source phase `t` in the central
coordinate; the positive transition adds neither.

In any closed coarse Hamiltonian cycle the number of negative
transitions is zero modulo `p` by closure of the first adjusted
coordinate. The sum of the source phases over the negative
transitions is also zero: summing the changes in `t²` gives
`Σ ηt=0`, and summing the source phases over all coarse vertices
gives `Σ t=0`. Thus the affine central increments sum to zero.
Repeating such a coarse cycle cannot reach the remaining
cosets. [G24](PRIME_FIFTH_RANK_TWO.md#outside-line-quotients)
keeps the fixed sign pairing but takes a directed Hamiltonian
cycle in the full Heisenberg digraph, not a repeated coarse cycle.

## Repeated fixed positive sweeps miss an outside-line phase

In [G23's outside-line coordinates](PRIME_FIFTH_INDEX_CUBE.md#outside-line-the-join-exponent-matches-an-inside-endpoint),
suppose the only projected endpoints are `δ,δ⁻¹`. Fix a word of
`p` positive joins with inside signs `ε_j`, and let `d=Σ_j ε_j`
in `F_p`. At the start of each sweep, the exponent `i` advances by
`d` and `y` by a constant `v`, because adding the initial exponent
to all `p` summands does not affect their sum. At phase `t` within
the sweep, the initial exponent contributes another `t i` to `y`,
so the stride in `y` is `v+td`. It vanishes at some phase if
`d≠0`. If `d=0`, the signs must all agree, and the exponents being
summed form an arithmetic progression of length `p`, giving `v=0`.
In either case the fixed word misses all other values of `y` at a
phase, independently of the central coordinate.

## Naive `p`-round coarse cycles fail to close at `q ≥ p²`

In [G21](CLASS_TWO.md#rank-two-defect-at-order-p⁵), the untwisted
coarse cycle on `C_p × C_p` uses `p` rounds of `p − 1` positive steps
`X = (1, 0)` and one negative step `Y = (−1, −1)`, closing because
`p(p − 2) ≡ 0 (mod p)`. Extending this formula directly to
`q = p²` (`K₂ ≅ C_{p²} × C_p`) as `p` rounds of `p² − 1` positive
steps and one negative step ends at phase `p(p² − 2) ≡ −2p ≢ 0 (mod p²)`
for every odd prime `p` (`naive_p2_nonclosure` in
`PrimeSixthClassTwo.lean`), so it cannot be repeated to drift the
second coordinate. [G25](PRIME_SIXTH_CLASS_TWO.md) replaces it with
`(X^(p−1) Y)^q`, which is bijective and closes for every `q = pᵃ`.

## Where class-two elementary drift lifts stop

The G25 rank-two drift lift relies on odd `p` (for `2⁻¹`, `−2 ≠ 0`,
`gcd(p − 2, q) = 1`, and the undirected prefix criterion), so `p = 2`
at order 64 lies outside its scope (and above the G13 census at order
47). At odd primes, a non-elementary-abelian defect `W ≅ C_{p²} × C_p`
forces `q ≥ p²` and `|H| ≥ |W| ≥ p³`, first appearing at order `p⁸`
(`non_elem_defect_lower_bound` in `PrimeSixthClassTwo.lean`), and
elementary defects `C_pʳ` (`r ≥ 3`) over nonabelian `H` also lie
beyond the current steering/drift construction.

## Some fair inside families cannot be lifted by fixed-profile sweeps

In `D₈ × C₂`, write `r` for an order-four rotation, `s` for a
reflection and `z` for the central factor. Let `H = ⟨s,z⟩`, with
inside colors `s,z` and outside color `c = rs`. The square on `H`
has Hamiltonian paths with profiles `(2,1)` and `(1,2)`. The former
end at displacement `z`; both `z` and `c` are involutions, and
`zc` has order two, so copying this path over all four cosets with
one join per block is impossible. Restricting to the other profile
cannot be fair inside. G26 therefore needs direct certificates as
a fallback, not just better search for constrained inside paths.

## One endpoint direction or short periodic words fail in `UT₄(F_p)`

At order `p⁶), take `H=⟨1+E₁₂,1+E₃₄⟩` and the join
`c=1+E₂₃`. Reusing one displacement and its inverse restricts
the `p⁴) cosets to a subspace of at most `p³` starts, even
with arbitrary signs on the joins. Repeating a fixed word of
`p` transitions is also insufficient, even with several
displacements: it can visit at most `27` starts for `p=3` and
`p²` otherwise. [G27](PRIME_SIXTH_HIGHER_CLASS.md#an-index-p⁴-family-the-unitriangular-group)
does lift this deletion by varying displacements at a fixed profile
and modifying one slot of a length-`p²` coarse cycle. Neither
obstruction is a counterexample to fair traversal.
