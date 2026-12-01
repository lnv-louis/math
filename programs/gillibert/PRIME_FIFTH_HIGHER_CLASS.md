# G22 — Higher-class groups of order `p⁵`: small primes and index lifts

**Result.** Every connected undirected Cayley graph on a group of
order 32 or 243 has a fair traversal. For all odd primes, the
deletion-lift method reduces the higher-class order-`p⁵` problem to
nonnormal subgroups of order `p²`. We give further lifts in that case
and prove fairness for two infinite class-three families. The
remaining order-`p⁵` cases are not settled here.

## Reduction by deletion

For odd `p`, take the inverse pairs as colors; each has the same
number of edges, and left translations are transitive on the edges
of each color. Thus equal expected color counts in a rational
mixture of Hamiltonian paths suffice. Use induction on the number
of colors `k`. A connected deletion is fair by induction. If
deleting `c` leaves a proper subgroup `H`, then `G = ⟨H,c⟩`.
The case `|H|=1` cannot occur in a higher-class group.

A block is an identity-starting Hamiltonian path in the inside
graph, translated to start at a vertex `g`. It covers `gH`. A block
with endpoint displacement `δ` followed by a join of color `c`
moves the next start to `gδc^η`, `η = ±1`. Different blocks may
have different displacements as long as they have the same profile.
In particular a translated reverse realizes the inverse displacement
at no profile cost. If the starts visit each left coset once, omit
the final join. The lifted profile is the inside profile multiplied
by `[G:H]`, plus `[G:H]−1` joins of color `c`. If this works for
each member of an inside fair family, it gives the row required by
[G19's deletion mixing](PRIME_FOURTH_CLASS_TWO.md#deletion-lift-mixing):
writing `h = |H|`, we have
`k ≤ (h+1)/2 ≤ h` and `k([G:H]−1) ≤ |G|−h < |G|−1`.

For normal `H` (in particular, at index `p`), use consecutive
powers of `c` in the cyclic quotient.

If some essential deletion leaves order `p`, use the sparse two-color
argument of [G20](PRIME_FOURTH_MAXIMAL.md#sparse-two-color-cycles)
directly for the whole generating set. For any inside color `a`,
the pair `a,c` generates `G`. In Witte's arc-forcing lift the upper
coset-cycle lengths can only be `p,p²,p³,p⁴`, giving the directed
cycle with at most `1/p+1/p²+1/p³+1/p⁴ < 2/(p+1) ≤ 1/k` of the
`c)-color. Cut a `c)-edge; the `c)-fraction decreases. Swap the
roles, cut an `a)-edge, and the `c)-fraction is now above `1/2`.
Mix to fraction `1/k` and average this construction over all inside
colors. For all other essential deletions the inside graph is fair
by G17 (order `p³`), G19/G20 (order `p⁴`), or the abelian result
(order `p²`).

## All lifts at index `p²`

Take a maximal subgroup `M` containing `H` and pass to the quotient
by the core `K = ⋂_{g∈G} gHg⁻¹`. The core quotient does not change the
set of left cosets or the projected block transitions. Write `A=M/K`
and use bars implicitly for images. The `p` orbits of `M) on left
cosets each have size `p`, and the induced permutation group on each
is cyclic of order `p` (it is a transitive `p`-subgroup of `S_p`).
The product of these actions has kernel `K`, so `A` is elementary
abelian, of dimension at most `min(p,4)`. Its conjugation automorphism
`T` by `c` satisfies `T^p=1`, and `w=c^p ∈ A` is fixed by `T`.
Let `L:A→F_p` be a linear form with kernel the image of `H`.
The coset of `m c^i` is specified by `(i,L(T^{−i}m))`, with
`0≤i<p`. The common kernel of all `L T^i` is zero.

For nonnormal `H`, its image is nonzero. Use the prefix-profile fair
family of [G21](CLASS_TWO.md#the-endpoint-condition-propagates)
on `H` (its commutator subgroup is cyclic, since `|H|=p³`).
For each profile, the endpoint condition applied to a nonzero linear
form on `H/K` gives an endpoint `δ` nonzero in `A`. Write
`f(j)=L(T^j δ)`. The nilpotent `T−1` and the binomial formula show
that `f` is a polynomial of degree at most three, with `f(0)=0`.
It is nonzero by the common-kernel condition. A positive sweep of
`p` joins, using displacements `ε_jδ` at phase `j`, translates
the state in `A` by `V=w+Σ_j ε_j T^j δ`. At phase `i` the stride
between sweeps is `τ+Σ_j ε_j f(j−i)`, where `τ=L(w)`. Nonzero
stride at every phase covers all the cosets in `p` sweeps.

- **Linear:** if `τ≠0`, all positive signs give stride `τ`. Otherwise
  `w=0` by the common-kernel condition. Write the state in the plane
  spanned by `δ,(T−1)δ`: the second finite difference and the same
  common-kernel condition give `(T−1)²δ=0`. Now use G20's linear splice
  with `ε=η`: `p−1` positive transitions and one negative transition
  per level, again omitting the last join.
- **Quadratic:** divide the stride by twice the leading coefficient so
  the polynomial is `j²/2+bj`. Apply
  [G20's quadratic sweep](PRIME_FOURTH_MAXIMAL.md#if-h--z--1-quadratic-sweeps)
  for this normalized `b,τ`. This includes its exceptional word in
  characteristic five: when `τ=0`, `w=0`, and at any phase the
  projected level is the sum of the signed polynomial contributions
  `ε f(j−i)` from the preceding steps. Thus the exceptional word
  has the same coset trace as in G20.
- **Cubic:** this can only require a new construction when
  `dim A=4`, so `K=1`, `H ≅ C_p³`, and `p≥5`. In the
  ordered prefix construction on `H`, let `a` be the first
  independent color. The `p²` lines of `a` are traversed in
  blocks, and independently reversing any of them changes only
  the endpoint along `a`, by `±2a` relative to a fixed orientation.
  Give all lines the same initial orientation. By choosing how many
  to reverse, the available displacements include every `δ+u a`
  with `u∈F_p`. In the all-positive sweep the unadjusted stride is
  constant, since the sum of the phase translates of `f` is
  independent of the phase. Put `g(t)=L(T^t a)`; it has degree
  `d∈{1,2,3}` because `g(0)=0` and the common kernel is zero.
  Modify the displacements at phases `0,…,d`, using the coefficients
  of the `d`th forward difference of `g` multiplied by one common
  scalar. This adds a constant to the stride, by the finite-difference
  identity. Its coefficient is `d!` times the nonzero leading
  coefficient, so choose the scalar to make the final stride 1.

## Some lifts at index `p³`

Here `|H|=p²`. Suppose the core quotient is class at most two.
Then the core is nontrivial since the original group is of
higher class, so the quotient has order at most `p⁴`. Its relative defect in G21
is cyclic: the noncyclic defect there requires order at least `p⁵`.
Apply G21's cyclic-defect lift in the core quotient. Each desired
inside profile is realized in the original `H` with a displacement
detected by the required nonzero linear form, pulled back from the
quotient as in G21. Only the coset starts are computed in the
quotient; the blocks still cover the original cosets.

### A line in the abelian maximal subgroup

Suppose the core quotient has order `p⁴` and class three, and the
image of `H` is contained in its abelian maximal subgroup `A`.
For `p≥5`, we give a lift with a fixed inside displacement and its
inverse. By G20's structure calculation the image of `H` is a line
outside the derived subgroup `D≅C_p²`. It lies outside `D` because
it generates the quotient together with `c`. Therefore
`A = ⟨δ,D⟩≅F_p³` for any nonzero projected endpoint `δ` in the
line, available for every inside profile by G21. The outside
generator `c` acts by `T=1+N`, with cyclic basis
`δ,Nδ,z=N²δ`, and `c^p=τ z` for some `τ∈F_p`. Let
`v_j=T^jδ`. At phase `i), the fiber of left cosets is
`A/⟨v_i⟩`. Again all joins are positive, and a sweep with signs
`ε_j` translates by `V=τz+Σ_j ε_j v_j`.

We use two sweeps. The ordinary sweep has signs all `σ` except for
flips at phases `r=p−2` and `j` distinct from the last two phases
`r,s=p−1`. The modified sweep flips the ordinary signs at `r,s`.
Its displacement is `V+W`, where `W=2σ(v_r−v_s)`. Put
`h=(r+s)/2`, `t=j−h`, and
`u=(σ τ−1/4−t²)/2`. Choose a linear form `ℓ` with
`ℓ(v_i)=(i−h)²+u` (the coordinate functions of `v_i` span
all quadratics). We have `ℓ(z)=2`, `ℓ(W)=0`, and
`ℓ(V)=2τ−2σ(1/4+t²+2u)=0`, using `Σ_i v_i=0` for `p≥5`.
The top coordinate of `V` is `−4σ≠0`, while `W` has zero
top coordinate and is nonzero, so they span `ker ℓ`.

We need `−u` nonsquare. For `p≥11`, choose the sign with
`σ τ≠1/4`; the nondegenerate quadratic `(t²+1/4−σ τ)/2`
has at least `(p−3)/2` nonsquare values counted by input, by
G20's conic argument. Exclude `t=±1/2` and choose any remaining
such input. For `p=5,7` the two-flip choice is checked in Lean
for each `τ`. Then `ℓ(v_i)≠0` for every phase, so `V,W` project
to a basis of every fiber.

Use `p` rows, each consisting of `p−1` ordinary sweeps and one
modified sweep. A row advances the start by `W` because `pV=0`.
At phase `i`, the starts usually have the ordinary offset plus
column times `V` plus row times `W`. The only exception is at
phase `s` in the modified sweep: its offset differs by `2σ v_r`,
which equals `W` modulo `⟨v_s⟩`. Thus at that phase the final
column simply rotates the row number by one. Every fiber is
visited exactly once. Omit the last join, as before.

### A line outside an abelian maximal subgroup of exponent `p²`

Keep the class-three order-`p⁴` core quotient, but put the
projected line outside `A` and assume `A` has exponent `p²`.
Write the line as `⟨δ⟩`, let `T=1+N` act on `A` by conjugation
by `δ`, and write `c=mδ^r`. Now `m∉D`, since `δ,c` generate,
and `N(A)=D≅C_p²`, with `z=N²m) spanning the center. Since
`A/D` is cyclic of order `p` and `D` has exponent `p`,
the order of `m` is `p²`, and `pm` is nonzero in the center.
The left coset of `xδ^i` is specified by `x∈A`.

Choose `e=±1` with `α=e+r≠0`. For a join of sign `η), use the
inside displacement `δ^{eη}`, so starting at the identity preserves
`i=αt`, where `t` is the coefficient of `m` in `A/D`.
The positive and negative transitions add, respectively,
`T^{αt+e}m` and `−T^{α(t−1)}m` to `x`. Modulo the center,
the positive increments have zero sum as `t` runs through the
phases, so they are the successive differences of a function
`F(t)` in `A/⟨z⟩` with first coordinate `t). In the adjusted
state `x−F(t)` modulo the center, a positive step keeps the
level along `Nm`, while a negative step adds `e Nm`:
the latter increment is `T^{α(t−1)}(T^e−1)m`.
Use `p−1` positive steps followed by one negative step, for
`p` rows. This visits the `p` phases at each of the `p` coarse
levels. Each row starts at a phase two less than the preceding
one, so at every position of a row the exponents of `T` in the
increments range over all of `F_p` across the rows.

For `p≥5`, the sum of the `p` terms `T^j m` in `A` is
`pm`: the coefficient sums of `j` and `binom(j,2)` are divisible
by `p` and both `Nm` and `N²m` have order `p`.
Counting the positions with their signs, the full coarse cycle
advances by `(p−2)pm` in the center, and restores `i`.
This is nonzero, so repeating the cycle `p` times covers the
central fiber over each coarse start. Omit the last join.

## Infinite families and remaining cases

The reductions prove fairness whenever every pair `(H,c)`
with `|H|=p²` and `G=⟨H,c⟩` satisfies a covered lift condition.
The same criterion works for a single generating set if it holds
for all such pairs from its subsets, as required by the induction.

In particular, consider rank-three groups (`G/Φ(G)≅C_p³`) in
which no two commuting elements of order `p` have independent
images in `G/Φ(G)`. No subgroup of order `p²` can supplement
one color: a cyclic subgroup has image of rank at most one, and
a noncyclic one would give the forbidden commuting pair. For
`p≥5` this yields the following two infinite class-three families,
which are not isoclinic at any fixed `p`:

1. Let `U=F_p³⋊C_p`, with action by a single unipotent Jordan
   block, and centrally amalgamate `Z(U)` with the subgroup of
   order `p` in `C_{p²}`. The group `U` has class three and
   exponent `p` by the orbit-sum formula. In the central product
   the derived and Frattini subgroups both equal `U'`, of order
   `p²`. Every element of order `p` lies in the embedded `U`,
   because multiplying by the new central generator changes its
   `p`th power by a nontrivial central power unless the generator
   exponent is a multiple of `p`. Two independent images in
   `U/U'` do not commute, as seen in the Heisenberg quotient
   `U/Z(U)`. The center of the central product has order `p²`.
2. Use the class-three Lie ring on the abelian group generated by
   `a,b,d` of order `p` and `e` of order `p²`. Set `z=pe`
   and use brackets `[a,b]=d`, `[a,d]=[b,e]=z`, with all other
   distinct basis brackets zero up to antisymmetry. The bracket
   respects additive orders, and Jacobi holds on basis triples
   (`z` is central and `[d,e]=0`). The class-three
   Baker–Campbell–Hausdorff product is defined since `p≥5`:
   the Lazard correspondence identifies the lower central
   subgroups and the center, and `p`th powers are `p`-multiples.
   Here the derived and Frattini subgroups are both
   `⟨d,z⟩`. Elements of order `p` project to the plane
   spanned by `a,b` there, and an independent pair has a
   nonzero bracket modulo `⟨z⟩`, hence does not commute in the
   group. This group has center `⟨z⟩`, of order `p`, so its
   central quotient has a different order from the first example.

For `p≥5`, the remaining deletion-lift cases have nonnormal
`H` of order `p²`: trivial core, or an order-`p` core with a
class-three quotient in which the projected line is outside the
abelian maximal subgroup and that subgroup has exponent `p`.
This is a boundary of the argument, not a counterexample or a
classification of nonfair groups.

[G23](PRIME_FIFTH_INDEX_CUBE.md) subsequently covers all core-free
rank-three deletions and two kinds of outside-line profiles.
[G24](PRIME_FIFTH_RANK_TWO.md) closes the remaining cases.

## The small primes

For `p=2` use [G12](RESULTS.md#g12--splitting-generating-sets-cayley-graphs-through-order-32-and-all-vertex-transitive-graphs-through-order-31).
For `p=3` only the index-27 lifts remain after the general
index-`p²` result. GAP's SmallGrp library supplies all 32
higher-class group types of order 243 and, for each, representatives
of the automorphism orbits of the relevant `(H,{c,c⁻¹})` with
`|H|=9`. For cyclic `H`, the G10 cyclic-block profiles have
generator endpoints, and the census checks each inverse pair of
generators independently. For elementary abelian `H`, the G10
profiles use three first-color line blocks and two second-color
joins. Independently orienting the lines realizes any first-line
displacement; orienting the joins gives either nonzero displacement
in the quotient by the first line. Over `F_3` this supplies all
endpoints outside that line, and we check each of the four first
lines. In both cases the certificates can change endpoints from
block to block without changing the prescribed inside profile.

The Python checker replays 557 words and checks all 27 left
cosets each time. Each word is independent of the solver that found
it. Class at most two at order 243 is already covered by G21.

Run from this directory with GAP and SmallGrp installed. The
certificates use the table and orbit ordering of GAP 4.11.1
with SmallGrp 1.4.1:

```sh
gap -q -b -c 'Read("prime_fifth_groups.g");; ExportPrimeFifthGroups(3);; QUIT;' > groups-243.json
python3 prime_fifth_census.py groups-243.json prime_fifth_certificates.json
```

In a Mathlib project run
`lake env lean -DwarningAsError=true /absolute/path/to/PrimeFifthHigherClass.lean`.
Lean checks the sparse bound, the finite differences, the
two-sweep offset bijection and the sign choices in characteristics
five and seven. The subgroup reductions are on paper; the order-243
group enumeration and word replay use GAP and Python, not Lean.
