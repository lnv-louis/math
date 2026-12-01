# G16 — Cartesian products and a central lifting obstruction

## Cartesian products preserve fair traversal

**Theorem.** If two finite vertex-transitive simple graphs have fair
traversals, their Cartesian product has a fair traversal.

Let the factors be `X` and `Y`, with orders `n,m`, degrees `d,e`,
and edge sets `E_X,E_Y`. A one-vertex factor can be dropped. Otherwise
both degrees are positive because a fair traversal contains a
Hamiltonian path. Sampling uniformly from each fair multiset gives
paths `P,Q` with probabilities `(n−1)/|E_X|` and `(m−1)/|E_Y|`
of using any particular factor edge.

Traverse the copies of `X` in the vertex order of `Q`. In the first
copy use `P` and then alternate between `P` reversed and `P`
forward. Each join keeps its `X)-coordinate fixed and follows an edge
of `Q`. This is a Hamiltonian path: each copy is visited once and
traversed in full. Apply an independently uniform automorphism of
`X` to the whole path (acting only on the `X)-coordinate). Given
`P,Q`, the `X)-coordinate of each join is now uniform. In each row,
the probability of using a particular `X)-edge is unchanged, since
`P` gives the same probability to every `X)-edge. For a fixed
`Y)-edge the join exists exactly when `Q` uses that edge.

This gives the first row below; exchanging the roles gives the second.
The columns are usage probabilities for each individual product edge
of the indicated type.

| Family | `X`-edge | `Y`-edge |
| --- | --- | --- |
| Copies of `X` | `(n−1)/|E_X|` | `(m−1)/(n |E_Y|)` |
| Copies of `Y` | `(n−1)/(m |E_X|)` | `(m−1)/|E_Y|` |

After multiplying all entries by `nmde/2`, the two rows are
`((n−1)me,(m−1)d)` and `((n−1)e,(m−1)nd)`. In the first row
the first entry is strictly larger, since `1 ≤ e` and `d ≤ n−1`;
in the second row the opposite holds by symmetry. Weight each row
by the absolute difference of the two entries in the *other* row.
The two weighted columns are equal and positive. Normalize the
weights and clear denominators of the resulting rational distribution
to obtain a fair multiset. [NilpotentTraversal.lean](NilpotentTraversal.lean)
checks this weight computation as `Gillibert.cartesianMix`.

**Cayley consequence.** If each factor of a direct product has a fair
Cayley graph, the union of the factor generating sets, embedded in
their own coordinates, defines a fair Cayley graph on the product.
In particular let `G` be finite nilpotent and suppose every member
of its inverse-closed generating set has prime-power order. Every such
generator belongs to its own Sylow factor, so its Cayley graph is fair
provided the induced Cayley graphs in the Sylow factors are fair.
Each induced set generates its factor by projection. The theorem
also applies to direct factors of the same prime-power order. For
example it covers the Cartesian Cayley graphs on every finite power
of `D₈` (the dihedral group of order eight), using G8 for each factor.
Already `D₈ × D₈` is beyond the order-47 census, is not Iwasawa
(it contains `D₈`), is not dihedral (its exponent is four), and
has no abelian subgroup of index two (each projection of an abelian
subgroup has order at most four).

This does not treat arbitrary generators with multiple nonidentity
coordinates. Taking powers to isolate Sylow components changes
the permitted edges, so Sylow factorization alone is not a reduction
of the general conjecture to p-groups. G13 already covers all
nilpotent Cayley graphs through order 47, with no generating-set
restriction.

## Zero voltage for every quotient Hamiltonian cycle

Take the order-27 upper unitriangular group over `F₃` in coordinates
`(x,y,z)`, where `x,y,z` are the entries in positions `(1,2),(2,3),(1,3)`:

```text
(x,y,z)(a,b,c) = (x+a, y+b, z+c+xb).
```

Let `u=(1,0,0)`, `v=(0,1,0)`, and use the generating set
`{u,u⁻¹,v,v⁻¹}`. The commutator of `u,v` generates the center
`Z={(0,0,z)}`. The quotient is `C₃ □ C₃` as a Cayley graph,
with unique prescribed lifts of its oriented edges. The voltage
(net change of the third coordinate) of a lifted quotient cycle is
`∑ x Δy` in `F₃`. It is independent of the initial lift. It is
invariant under translation of the quotient cycle since
`∑ Δy=0`. Swapping axes negates it: on an axis step
`Δ(xy)=x Δy+y Δx`, whose cycle sum is zero.

Every quotient Hamiltonian cycle has zero voltage. Each direction
occurs at least three times: the steps in that coordinate form a
closed walk visiting all three values, which cannot be done in two
steps. There are nine steps in all, so after swapping coordinates
if needed there are either three or four horizontal steps.

- With three horizontal steps, they must have the same sign and
  visit the three columns cyclically. Each column is traversed in
  one block of three vertices using two vertical steps of the same
  sign. Closure in the vertical coordinate forces all three block
  signs to agree (the sum of the three signs vanishes modulo three).
  The voltage is then a multiple of `0+1+2=0` in `F₃`.
- With four horizontal steps, there are two of each sign by
  closure. Their cyclic sequence cannot alternate, since that
  visits only two columns. Rotate the cycle and translate it so the
  column sequence is `0,1,2,1,0`. The columns 0 and 2 are each
  traversed in one block of three vertices, with two vertical
  steps of signs `ε₀,ε₂ ∈ {−1,1}` respectively. The remaining
  vertical step is in column 1, with sign `ε₁`. Closure gives
  `2ε₀+2ε₂+ε₁=0` in `F₃`, so `ε₀=ε₂=−ε₁`. The
  voltage is `4ε₂+ε₁=0` in `F₃`.

Thus every quotient Hamiltonian cycle lifts to three disjoint
nine-cycles, never one spanning cycle. The usual strategy of
repeating a quotient Hamiltonian cycle with nonzero voltage (the
factor group lemma) cannot work for this central quotient. The
coordinate assertion is checked independently in Lean as
`Gillibert.Heisenberg3.hamiltonianCycle_voltage_zero`. The check
enumerates four moves at each step, pruning repeated quotient
vertices before closure, with a proved soundness lemma and kernel
reduction for the closed finite check.

The graph itself is fair. The word `uuv uuv uuV uuv uuV UUV uuV uuv uu`
(uppercase denotes inverses, spaces are only separators) visits all
27 vertices from the identity and has profile `(18,8)`. Swapping
`u,v` gives profile `(8,18)` by the automorphism
`(x,y,z) ↦ (y,x,xy−z)`. Both colors have 27 edges, so taking all
left translates of the two paths is fair. The existing census
checker replays this family in [test_small_cayley.py](test_small_cayley.py).

For comparison, the directed positive generators `u,v` cannot
realize `(18,8)`. Eighteen `u)-edges force each of the nine left
cosets of `⟨u⟩` to be one block of three vertices, using two
successive `u)-steps. The joins must use `v`, so the block starts
advance by right multiplication by `u²v`. This element has order
three: `(u²v)^3=1` by the multiplication law. The path therefore
returns to a block after three joins. The vector satisfies the G10
rank bounds (both individual ranks are 18 and the total is 26),
so the exact directed rank-polytope description fails even for a
class-two p-group. Neither obstruction rules out fair traversal
for arbitrary p-groups.

## Reproduction

In a Mathlib project, run
`lake env lean -DwarningAsError=true /absolute/path/to/NilpotentTraversal.lean`.
From this program directory run `python3 -m unittest discover -s .`.
