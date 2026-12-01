# G17 — Fair traversal on groups of order `p³`

**Theorem.** For every prime `p`, every connected undirected Cayley
graph on a group of order `p³` admits a fair traversal.

For `p = 2` this follows from G12. The classification of groups of
order `p³` for odd `p` gives the abelian groups and two nonabelian
groups: the modular group `C_{p²} ⋊ C_p` and the Heisenberg group
`H_p`. G10 covers the abelian groups and the modular group. For the
latter, using coordinates `(a,b)` with action `a ↦ (1+p)^b a`,
the `p`th power of `(a,b)` is `(pa,0)`: the additional term
`pba·p(p−1)/2` vanishes modulo `p²`. The elements of order
dividing `p` thus form an abelian subgroup (`p | a`). Subgroups of
order at least `p²` are normal, and the smaller subgroups lie in
that abelian subgroup and permute with one another.

## A two-color path by splicing zero-voltage lifts

Write the Heisenberg multiplication over `F_p` as

```text
(x,y,z)(a,b,c) = (x+a, y+b, z+c+xb).
```

Take `u=(1,0,0)`, `v=(0,1,0)`. The center is the `z)-axis;
the commutator of two elements on projecting to the `(x,y)` plane
has central coordinate equal to their determinant. Thus a subset
generates if and only if its images span that plane. Any ordered
pair with independent images can replace `(u,v)`: for a pair
`(a,b)`, the coordinate map `(x,y,z) ↦ bʸaˣ[a,b]ᶻ`, with
`[a,b]=aba⁻¹b⁻¹`, is a bijective homomorphism. It uses centrality
of the commutator and the fact that all nonidentity elements have
order `p`. In particular exchanging the two colors is possible;
in standard coordinates the swap is `(x,y,z) ↦ (y,x,xy−z)`.

On a vertex define its row `y`, column `j=x+y`, and lift
index `h=z+y(y+1)/2`. A right `u)-step increases `j` by one
and keeps `y,h` fixed. A right `v)-step increases `y,j` by
one and increases `h` by `j+1`. Thus for each `h` there is a
cycle visiting its `p²` vertices: in each row take `p−1`
`u)-steps from column 0 to column −1, then a `v)-step to
column 0 of the next row with no change of lift index.

In the cycle with lift index `h`, delete the `u)-edge from
column 0 to column 1 in row `h`. Traverse the resulting directed
path from column 1 to column 0 of row `h`, visiting all its
vertices. From that endpoint a `v)-step lands precisely at the
start for lift index `h+1`, by the step formula with `j=0`.
Visit the cycles in order `h=0,1,…,p−1`, omitting the final
join. This is a Hamiltonian path of profile

```text
(B,C) = (p³−p²−p, p²+p−1).
```

There are `p(p−1)−1` steps of color `u` per lift, and every
other step has color `v`. Equivalently, with superscripts
denoting repetition of moves, the word is `(D v)^(p−1) D`
where `D = u^(p−2) v (u^(p−1) v)^(p−1)), starting in row 0,
column 1, lift index 0. This construction splices lifts by
changing where they are cut, rather than requiring a quotient
cycle of nonzero voltage.

We use these `B,C` for `p ≥ 5` and use the G16 two-color
path with `(B,C)=(18,8)` for `p=3`. In both cases
`B+C=p³−1`, `B≥2C>0`, and `(p+1)C<2(p³−1)`.
For the general formula the differences in the last two
inequalities are `p³−3p²−3p+2` and `p³−2p²−1`,
respectively.

## Reduction to one color outside a plane

A color is an inverse pair of nonidentity generators. All colors
have `p³` edges, and left translation is transitive on each one.
It suffices to obtain equal expected color counts with a rational
distribution on Hamiltonian paths: clear denominators and take all
left translates.

Induct on the number of colors. If deleting every single color
leaves the graph connected, all the single-color deletions are
fair by induction and cover each edge equally often. Apply G12.
Otherwise fix a color `{a,a⁻¹}` whose deletion disconnects
the graph. The remaining generators project to a line in the
`(x,y)` plane: they cannot span the plane, but they must have
some nonzero image since adding one color makes them span.
They lie in its inverse image `N ≅ C_p²`, normal of index
`p`. Write `k ≥ 1` for the number of colors in `N` and
`n=p³`.

For any inside color with noncentral representative `b`,
the pair `(a,b)` has independent images. The preceding paths
give profiles `(B,C)` and `(C,B)` on `(a,b)`, using no
other colors. Call the first the outside-heavy path.

If the inside colors generate a cyclic subgroup, it is noncentral
and all its nonidentity elements have order `p`. So all `k`
colors are available for such paths, and `k ≤ (p−1)/2`.
Average the outside-heavy paths over the `k` choices of inside
color and separately average their swaps. Both averages are
already uniform within the inside colors; their outside counts
are `B` and `C`. We have
`C < (n−1)/(k+1) ≤ (n−1)/2 < B` by the inequalities above.
Mix the two averages to give the outside color that target count.
All inside colors then have the same count as the outside color.

## Mixing when the inside colors generate the plane

Now suppose the inside colors generate `N`. Choose one
noncentral inside color `b` and its outside-heavy path.
A second family traverses the cosets of `N` in the order of
successive powers of `aN`. Traverse each coset with any
Hamiltonian path of the inside Cayley graph, translated to
start at the entry vertex, and join by an `a)-step. Normality
ensures the join always reaches the prescribed next coset.
These paths have `X=n−p` inside steps and `J=p−1` outside.

Use positive rational weights `β` for the inside-block family
and `γ` for the outside-heavy path, with unnormalized target
one step of each color:

```text
βX + γC = k,     βJ + γB = 1.
```

Here `X>kJ` since `k ≤ (p²−1)/2` and
`X=p(p−1)(p+1)`, and `kB>C`. Thus the determinant
`XB−JC` and both numerators `kB−C` and `X−kJ` are
positive. Also `γB<1`, so `γC<1/2`.

The residual inside counts are `r_b=1−γC` and `r_i=1`
for every other inside color. Their sum is `R=k−γC=βX`.
Apply G10's profile polytope to `N), taking one orientation of
each inside color; a directed path in these labels is also a path
in the undirected graph. A single inside coset needs normalized
masses `r_i/R` (multiply by `p²−1` for the step counts).
All masses are positive, and the only nontrivial rank inequalities
are for nonempty subsets of colors that lie in a cyclic subgroup
of order `p`. For such a subset of `t` colors the complementary
mass must be at least `(p−1)/(p²−1)=1/(p+1)`.

Let `s` be the sum of the residual counts on the complement.
The inside set generates `N`, so the complement is nonempty,
and `s>1/2`. The subset's residual sum is at most
`t≤(p−1)/2`. Hence the subset's residual sum is at most
`ps`, equivalently `s/R≥1/(p+1)`. This supplies every rank
inequality. Choose a rational realization of the internal mean
from G10 and use it in each coset. The weighted family then has
count one of every color, as required. Normalize and translate
to obtain a fair multiset.

## Reproduction

In a Mathlib project run
`lake env lean -DwarningAsError=true /absolute/path/to/HeisenbergTraversal.lean`.
The Lean file checks the coordinate identities, the finite-index
ordering and joins of the spliced path, and the residual mixing
bounds. The group classification and the use of G10 and G12 are
on paper. In this program directory, `python3 -m unittest discover -s .`
also replays the spliced word at `p=3,5,7,11,13`.
