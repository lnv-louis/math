# G21 — Signed coset blocks in class two

**Theorem.** Every connected undirected Cayley graph on a group of
order `p⁵` of nilpotency class at most two has a fair traversal.
So does every connected undirected Cayley graph on a class-at-most-two
group of odd prime-power order with cyclic commutator subgroup,
of any order. Here Cayley graphs have at least two vertices.

For `p = 2`, the prime-fifth case is in the [G12 census](RESULTS.md#g12--splitting-generating-sets-cayley-graphs-through-order-32-and-all-vertex-transitive-graphs-through-order-31).
For odd `p` we prove the undirected version of [G10's profile
polytope](RESULTS.md#g10--cyclic-coset-factors-from-circulants-to-nonabelian-groups)
in both classes. The paths for each generator order are built from
prefix coset blocks. This replaces the separate deletion mixtures
of G19.

## Coordinates for one enlargement

Let `G = ⟨H,c⟩` be a class-at-most-two finite `p`-group, with
`H < G`. Put `D = G'`, `W = D/(D ∩ H)`, and
`q = [G : HD]`. Then `q > 1`: if `G = HD`, centrality of
`D` gives `D = H' ⊆ H`, contradicting `H < G`. Also
`[G:H] = q |W|`.

Factoring out the central subgroup `D ∩ H` does not change the
coset set. In the quotient, identify the image of `D` with `W`
and denote the image of `H` again by `H`. Now `H` is abelian,
`H ∩ W = 1`, and the normal abelian subgroup `HW` is
`H × W`, written additively. Write `c h c⁻¹ = h + B(h)`
for the homomorphism `B : H → W`. It is surjective: in the
quotient the commutators with `c) generate the whole commutator
subgroup, since `H` is abelian and the commutators are central.
Write `c^q = h₀ + w₀` in `H × W`. Conjugating by `c` gives
`B(h₀)=0`, and conjugating `H` by `c^q` gives `q W=0`.

Write a block start as `(h,w)cⁱ`. With integer phase `i` and
`v=B(h)`, its left coset is specified by `(i,z)`, where
`z=w−iv`, subject to `(i+q,z−w₀) ~ (i,z)`. Indeed right
multiplication by an element `k ∈ H` changes `(h,w)` by
`(k,iB(k))`, and changing the representative exponent by `q`
subtracts `(h₀,w₀)`. Running a translated inside path of endpoint
`δ` and joining by `c^η`, `η∈{1,−1}`, changes the coordinates by

```text
(i,v,w) ↦ (i+η, v+d, w+i d),    d=B(δ),
z ↦ z−η(v+d).
```

In the original group, each block covers its whole left coset. Thus
visiting every coset once gives a Hamiltonian path, with exactly
`[G:H]−1` joins of color `c`. The last inside path needs no join.

## Cyclic defect: two translations

Suppose `W` is cyclic and nontrivial. Fix a prescribed inside path
profile for which there is an identity-starting path with endpoint
`δ` such that `u=B(δ)` generates `W`. Read `δ` through the quotient
above. For the joins use that path or its translated reverse, with
displacement sign equal to the sign `η` of the join. Starting at
the identity, the transitions preserve `v=iu`. Put
`f=z+binom(i+1,2)u`. The positive transition adds `(1,0)`
to `(i,f)`, while the negative one adds `(−1,−u)`.
The adjustment is periodic in `i` modulo `q` since `q u=0`
and `q` is odd. Consequently the two transitions act by
translations on the abelian group

```text
K = (ℤ × W) / ⟨(q, −w₀)⟩.
```

Their sum is `(0,−u)`, so they generate. If `X=(1,0)`,
`Y=(−1,−u)`, `m=ord(X)` and `b=[K:⟨X⟩]`, take `m−1`
positive transitions per block and join by `Y` between the `b`
blocks. Within each block this visits its entire `⟨X⟩`-coset,
and the successive cosets are distinct because `Y` generates
the quotient. This argument allows arbitrary `w₀`, including
nonzero twists that do not generate `W`. The final phase modulo
`p` is `b(m−1)−(b−1)`: it is `−1` if `b=1`, and `1`
otherwise, since `p | q | m` and `b` is a power of `p`.

If `W=0`, the subgroup is normal. Use consecutive `c`-cosets
with positive joins; the final phase is `q−1 ≡ −1 (mod p)`.

### The endpoint condition propagates

Fix a generator order and construct a path recursively through its
prefix subgroups. At each prefix with cyclic defect at every step so
far, the profile constructed has the following property: for every
nonzero homomorphism `λ` from the prefix subgroup to `F_p), some
identity-starting path of that same profile has `λ`-nonzero endpoint.
The trivial subgroup starts the induction, and a generator already
in the preceding subgroup requires no enlargement.

For an enlargement with nontrivial cyclic `W), the composite of
`B` with the quotient to `W/pW ≅ F_p` is a nonzero
homomorphism on the original inside subgroup. The induction
property supplies the path required for the joins. The resulting
profile depends only on the inside profile and the index, not on
which path supplies the displacement. To check the property for
`λ` on the enlarged group, if `λ` vanishes on the inside subgroup,
it kills `D` as well and detects the final phase modulo `p).
That phase is nonzero by the calculation above. Otherwise, choose
the last inside block independently: by induction a path of that
profile and its translated reverse have different `λ)-displacements
because `p` is odd. At least one choice gives a nonzero endpoint
for the whole path. The same argument for the last block works
when `W=0`.

In a class-at-most-two group with cyclic commutator subgroup every
prefix subgroup has cyclic commutator subgroup, so all relative
defects are cyclic. This proves the required prefix construction
at arbitrary odd prime-power order in that case.

## Rank-two defect at order `p⁵`

At any enlargement with noncyclic `W`, surjectivity of `B) gives
`|H| ≥ |W| ≥ p²` (even before factoring out `D ∩ H`).
Since `q ≥ p` and `|G|=q |H| |W|` in the original group,
at order at most `p⁵` this forces equality: it is the final
proper enlargement, `q=p`, and `H ≅ W ≅ C_p²` with `B`
an isomorphism. In particular no factoring of `H` occurred.

Let `a,b` be the first independent inside colors in the prefix
order, starting with `a` as the first color. The inside path uses
an `a)-line in each of the `p` cosets of `⟨a⟩` and joins by
`b`, so it has the required prefix-optimal profile:
`p(p−1)` steps of color `a`, `p−1` of color `b`, and
zero of the other colors. The line orientations can be chosen
independently. Their endpoint shifts add to any element of
`F_p` along `a`, since sums of `p` signs run through all
residues modulo odd `p`. With the joins all of one sign, the
`b`-displacement can be either `1` or `−1`. Thus `d=B(δ)`
can be any pair `(d_a,d_b)` in the basis `B(a),B(b)` with
`d_b∈{1,−1}`.

Use `d_b=η` and first work only in the coarse coordinates
`(i,z_b)`. The signed transitions above (for `u_b=1`) give a
cycle of length `p²` visiting every coarse coset:

- If `(w₀)_b ≠ 0`, all positive joins give this cycle because
  `p` positive transitions shift the adjusted level by
  `(w₀)_b`.
- Otherwise, repeat `p−1` positive joins and one negative join,
  for `p` rounds. At a fixed adjusted level the starts before
  these `p` joins run through all phases. The negative join
  decreases the adjusted level by one, and after all rounds
  both the phase and adjusted level return to zero.

Repeat this coarse cycle `p` times. In repeat `j`, prescribe
`z_a=j` at every start, using residues `j=0,…,p−1`.
At each transition the free choice of `d_a` realizes the
prescribed next value by the formula for `z` (with the known
carry from `w₀` if the phase is reduced modulo `p`). This leaves
the coarse coordinates unchanged. All `p³` cosets are now visited
once; omit the final join. The rank-two step preserves the required
inside profile, and no endpoint condition is needed after this step.

## From prefix paths to fairness

For an ordered color set, let `T` be a prefix. Each enlargement
uses the same inside profile in all cosets, and every new join has
the new color. Consequently the final path has exactly
`n−[G:⟨T⟩]` edges from `T`. This saturates the upper bound
given by the necessary transitions between left cosets, for every
prefix of the order. The [G10](RESULTS.md#g10--cyclic-coset-factors-from-circulants-to-nonabelian-groups)
summation-by-parts argument therefore gives the full rank-inequality
polytope for undirected color profiles, and its uniform target lies
in that polytope: if there are `k` colors and `T` is a proper
subset of size `t`, then `k, |⟨T⟩| ≥ t+1`.
All inverse-pair colors have `n` edges since the order is odd.
Clear denominators in the rational convex combination and include
all left translates to obtain equal positive edge multiplicities.

## What stops the fixed-displacement argument

Take `H = F_p²` embedded as the first summand in
`(F_p² × F_p²) ⋊ C_p`, where conjugation by `c` sends
`(h,w)` to `(h,w+h)`. For the two inside basis colors and
outside color `c`, deleting `c` gives precisely the rank-two
case, with `w₀=0`. If only one inside path and its reverse are
used, both `v` and `w` stay on the line spanned by that path's
`B(δ)`, regardless of the join signs. Hence at most `p²` of
the `p³` cosets can be reached. The varying-displacement lift
above repairs this at order `p⁵`. At order `p⁶), the free class-two
exponent-`p` group on `a,b,c` has independent central commutators
`[a,b],[a,c],[b,c]`. For `H=⟨a,b⟩`, the defect has rank two but
the inside group is Heisenberg. In general, the one-functional
endpoint property alone does not supply the simultaneous displacement
choices used by the rank-two lift. The general class-two case and
higher nilpotency classes at odd prime-fifth order are not settled here.

## Verification

In a Mathlib project run
`lake env lean -DwarningAsError=true /absolute/path/to/ClassTwoTraversal.lean`.
Lean checks the level update, both signed translations, phase
change, independent control of a level, and the product bijection
used for the coarse-cycle repeats. The group reductions and
profile assembly are on paper. The Python suite
(`python3 -m unittest discover -s .` here) checks the obstruction
at order 243, cyclic twists, and the rank-two Hamiltonian paths
with and without twists at `p=3,5`.
