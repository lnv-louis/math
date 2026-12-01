# G18 — Three colors on the prime-four Heisenberg product

**Theorem.** Let `p` be odd prime and `H_p` the Heisenberg group
of order `p³`. Every connected undirected Cayley graph on
`G = H_p × C_p` with three inverse-pair colors is fair. These
are exactly the graphs on this group whose color sets are minimal
generating sets. The generators need not be confined to the factors.

Use coordinates `(x,y,z,d)`, with the first three multiplied as
in [G17](HEISENBERG.md) and the last added modulo `p`. The commutator
subgroup is the `z`-axis, and commutators are determinants in the
`(x,y)` coordinates. A set generates if and only if its images in
`(x,y,d)` span that three-dimensional space. Indeed, spanning implies
that two generators have independent `(x,y)` projections, so their
commutator supplies the entire kernel of the projection to `(x,y,d)`.
In particular minimal generating sets project to bases.

## Lift the two-color paths

Choose representatives of the three colors. A noncommuting pair
`a,b` generates a subgroup `H` isomorphic to `H_p`: the same
normal form `bʸaˣ[a,b]ᶻ` as in G17 is injective by independence of
the two `(x,y)` projections and the commutator's order. It spans the
subgroup since both generators have order `p` and their commutator
is central. The subgroup contains the commutator subgroup of `G`,
so is normal. The third generator `c` is outside it and generates
the order-`p` quotient.

Take the G17 path heavy in `a` and light in `b`, translated to
start at the identity. Traverse it in each of the `p` left cosets
of `H`, translating to start at the entry vertex, and use one
right `c`-step between consecutive blocks. Each join advances in
the quotient by `cH`, so the path visits every vertex exactly once.
Its profile in the order `a,b,c` is

~~~text
(D,L,J) = (pB,pC,p−1)
~~~

where `(B,C)=(18,8)` for `p=3` and
`(B,C)=(p³−p²−p,p²+p−1)` otherwise. Put
`t=(p⁴−1)/3`. We have `D+L+J=3t` and `L,J<t<D`.
For `p=3` the profile is `(54,24,2)`; for `p≥5`,
`p⁴−1−3L=p²(p(p−3)−3)+3p−1>0` and `J≤L`.

## Mix the profiles

If any generator is central, the other two must fail to commute.
Their subgroup `H` and the cyclic subgroup of the central generator
have trivial intersection (the central generator lies outside `H`)
and generate `G). The graph is Cartesian in these factors and is
fair by G16 and G17.

Otherwise all three `(x,y)` projections are nonzero; every
generator has a noncommuting partner, since the projections span.
The noncommutation graph on the three colors is either a triangle
or a two-edge path.

- For a triangle, cyclically rotate the assigned heavy, light and join
  colors. Averaging the three paths gives mean `(t,t,t)`.
- For a two-edge path, list its middle color first. The four available
  profiles are `(D,L,J)`, `(D,J,L)`, `(L,D,J)`, `(L,J,D)`.
  Give the first two weight `t−L` each, and the last two weight
  `D−t` each. All weights are positive. The first coordinate has
  mean `t`, and the last two are equal by symmetry and hence also
  have mean `t`.

Every color has `p⁴` edges: no generator is an involution. Left
translations are transitive on each color. Clear denominators in the
mixture and take all left translates to obtain a fair multiset.

## Where the general G17 reduction stops

Already on `H_3 × C_3`, take the four colors represented by
`u=(1,0,0,0)`, `v=(0,1,0,0)`, `uv`, and `a=(1,0,0,1)`.
Deleting any of the first three still leaves a spanning set in
`(x,y,d)`. The only essential deletion is `a`, and its other
colors generate the **nonabelian** index-three subgroup `H_3 × {0}`.
Thus G12 does not reduce this case by all single deletions, and the
G17 step of realizing the residual internal profile by the abelian
G10 polytope cannot be invoked. In fact that directed polytope is
not exact here: on the positive inside labels `u,v,uv`, the vector
`(18,8,0)` satisfies its rank inequalities (each singleton permits
18, and any pair generates `H_3`), but a realization would avoid
`uv` and contradict the G16 directed stride obstruction. Also
`a` with any one inside label generates a proper subgroup (orders
9, 27 and 27 respectively), so no two-color path on the whole group
can supply the outside-heavy term of G17 as written.

This is an obstruction to those steps, not to undirected fairness:
it does not exclude other profiles or mixing schemes. Arbitrary
generating sets on groups of order `p⁴), and arbitrary class-two
p-groups, are not settled here.

## Reproduction

In a Mathlib project run
`lake env lean -DwarningAsError=true /absolute/path/to/PrimeFourthTraversal.lean`
to check the profile bounds and the rational mixing arithmetic. The
group and path construction above is on paper, using the G17 path
certificates. In this program directory, `python3 -m unittest discover -s .`
checks exact translated families for the triangle and two-edge cases
at `p=3,5` and checks the order-81 deletion, subgroup and stride data.
