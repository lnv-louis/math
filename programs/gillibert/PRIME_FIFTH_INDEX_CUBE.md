# G23 — Further index-`p³` lifts at order `p⁵`

For `p≥5`, the [G22 reduction](PRIME_FIFTH_HIGHER_CLASS.md) leaves
nonnormal deletions `H` of order `p²`. The lifts below cover all
core-free deletions in rank three, and some profiles in the
outside-line quotient. As in G22 we work with one fixed inside profile
at a time and omit the last join.

## Rank three: change two displacements

Let `G/Φ(G)≅C_p³` and suppose `G` has class at least three.
Then `D=G'=Φ(G)` has order `p²`, the class is three, and
`Z₀=[G,D]` is central of order `p`. The image of `H` in
`G/Φ(G)` must have dimension two, so `H≅C_p²` and
`H∩D=1`. The map
`h ↦ [c,h] mod Z₀` is a nonzero linear map `H → D/Z₀`,
since `H` is abelian and `G=⟨H,c⟩`. Choose `b₀` spanning its
kernel and `d` outside it. If `b₀` is not central, write
`c b₀ c⁻¹=b₀ z` with `z` generating `Z₀`.

Fix a prefix profile with first color `a` and first independent
color `b`. [G21](CLASS_TWO.md#rank-two-defect-at-order-p) makes
every displacement `u a ± b` available. If `a` spans the
kernel, take `d=b`; then `d^η b₀^s` is available for
`η=±1` and all `s`. Otherwise take `d=a` and normalize
`b₀` to have coefficient 1 on `b`: the same displacements
are available with `s=±1`.

Modulo `Z₀`, the element `b₀` is central and belongs to the
image of `H`, so its exponent does not affect any coarse coset.
On further quotienting by `⟨b₀⟩`, the coarse lift is the
class-two order-`p³` problem for the line `⟨d⟩`. Take
displacement `d^η` before each join `c^η`. When `c^p`
survives in this quotient, each positive sweep advances by
`c^p`, since `(dc)^p=c^p` there. Otherwise use
[G20's linear splice](PRIME_FOURTH_MAXIMAL.md#if-z--h-linear-splice):
`p` rows of `p−1` positive joins and one negative join.
Either word traces all `p²` coarse cosets and closes: with all
positive joins `(dc)^{p²}=1` since the quotient has exponent `p²`,
and otherwise `c^p∈⟨d⟩` is central, so trivial, and the `p` splice
rounds end in the identity coset.
In particular the sum of the join signs is zero modulo `p`.

Choose two blocks in different phases `i,j` (the phase is the
exponent of `c` modulo `p`). In the free-`s` case start
with all `s=0` and compare with adding `+1,−1` at those two
blocks. In the sign-only case start with exactly `p` negative
signs, including one of the two chosen blocks but not the other.
Compare with flipping both chosen signs. Both words have zero
total `s` modulo `p`, so their return products lie in
`D`, since the `d`- and `c`-exponents also vanish in
`G/D`. Closure of the coarse trace puts the products in
`HZ₀`, hence in `Z₀` because `H∩D=1`.
The product changes by `z^{Δ(i−j)}`, where `Δ=±1` or
`±2` is the change at the first block. Indeed moving the two
insertions to the front conjugates them by their respective
prefixes, and conjugation by a phase-`i` prefix sends
`b₀` to `b₀ z^i`. Thus at least one word returns by a
nontrivial generator of `Z₀`. Repeat it `p` times. Centrality
and `H∩Z₀=1` imply every fine coset is visited exactly once.

If `b₀` is central, then `⟨b₀⟩` is the core of `H`,
since `H` is nonnormal. The quotient still has class three
because `H∩D=1`. This returns to G22's order-`p⁴`
quotient cases and the outside-line cases below.

## Outside line: the join exponent matches an inside endpoint

In G22's remaining order-`p⁴` core quotient, let the abelian
maximal subgroup `A` have exponent `p`, the inside line be
`⟨δ⟩` outside `A`, and the join be `c=mδ^r`.
Suppose the profile permits projected endpoints `δ^e,δ^{-e}`
where `e∈{1,−1}` and `e+r=0`. Write `T` for conjugation
by `δ`. With `N=T−1`, use the basis
`m,(N−N²/2)m,N²m` of `A`. The coordinates of `T^j m`
are `(1,j,j²/2)`. In `xδ^i` the coset is specified by
`x=(t,y,z)`. Use the adjusted coordinates
`L=y-et, K=z-t/2`.

An ordinary row uses `p−1` transitions `δ^e c` followed
by `δ^{-e}c^{-1}`. At each of its starts the exponent
`i` is zero, since both letters have net `δ`-exponent
zero. A positive transition increments `x` by `T^e m`,
and the negative one by `−m`. Thus the starts visit every
`t` with constant `(L,K)`, and the row advances
`(t,L,K)` by `(−2,e,1/2)`.

In one distinguished row, flip the two inside endpoint signs
at the last positive and the negative transition. The final
exponent `i` is still zero, and the latter transition still
increments `x` by `−m`. The changed positive transition
increments by `T^{-e}m`, differing from the ordinary one by
`(0,−2e,0)`. Only the last start in the row has this offset;
the whole row still advances `K` by `1/2`.

Take `p` rows with the first row distinguished. The resulting
word restores `t,i,K` and shifts `L` by `−2e`. Repeat it
`p` times. Each row index has a distinct value of `K`,
and for each fixed row and phase, varying the repeat visits
all `L` by the nonzero shift. This gives all `p³` cosets.

### Unrestricted projected displacement

In the same outside-line coordinates, if the profile permits
every projected endpoint `δ^u` including the identity, all
join exponents `r` are allowed. On a positive transition
`xδ^i → xδ^i δ^u c`, the first coordinate changes by
`T^{i+u}m`, so any one of `m,Tm,T²m` is available at each
step, regardless of the current `i`. These three vectors
form a basis. In their coordinates, visit the `p` points in
each first-direction line by positive steps, then use one
second-direction step to enter the next line. After `p`
lines use a third-direction step instead, and repeat for
`p` planes, omitting the final step. This lists every
`x∈A` once. In particular, for elementary abelian `H`
with an order-`p` core, this works for every prefix profile
whose first color is outside the core, by G21's unrestricted
first-color displacement.

## Scope

For `p≥5`, the noncentral kernel-line rank-three case (including
all core-free rank-three deletions) and the matching-exponent
outside-line case now have uniform lifts, as do all outside-line
profiles with unrestricted projected displacement. Core-free
rank-two deletions and the other outside-line profiles are not
settled by these arguments; both are settled in
[G24](PRIME_FIFTH_RANK_TWO.md).
