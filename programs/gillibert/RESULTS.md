# Results

## G24 — Fair traversal for all prime-fifth Cayley graphs

[G24](PRIME_FIFTH_RANK_TWO.md) closes the remaining index-`p³`
lifts for `p≥5`: all outside-line profiles via a directed
Heisenberg digraph, and core-free rank-two deletions via cyclic
transversals, a central splice, or regular subgroups. Together
with G21–G23 this proves fair traversal for every connected
undirected Cayley graph of order `p⁵`, for every prime `p`.

## G23 — Further index-`p³` lifts at order `p⁵`

[G23](PRIME_FIFTH_INDEX_CUBE.md) covers every core-free rank-three
deletion for `p≥5` by a two-displacement central splice. For the
outside-line core quotient of exponent `p`, it also covers profiles
with unrestricted projected displacement or an inverse endpoint
pair matching the join exponent. The other outside-line profiles
and core-free rank-two deletions are settled in G24.

## G21 — Fair traversal for class-two prime-fifth groups

[G21](CLASS_TWO.md) proves fair traversal for every connected undirected
Cayley graph on a group of order `p⁵` of class at most two, and on
every class-at-most-two group of odd prime-power order with cyclic
commutator subgroup. For odd `p`, the proof saturates all generator
prefix bounds using signed coset blocks; at rank-two defect it varies
the inside endpoints without changing their profile. For `p=2` the
prime-fifth case is G12. Lean checks the signed coordinate identities
and the independent level control.

## G20 — Fair traversal for all prime-fourth Cayley graphs

[G20](PRIME_FOURTH_MAXIMAL.md) proves fair traversal in maximal
class using sparse two-color Witte lifts and signed coset sweeps.
[Lean](PrimeFourthMaximal.lean) verifies the sweep identities and
the exceptional characteristic-five certificate. Together with
G19, this covers every group of order `p⁴` for every prime `p`.

## G19 — Fair traversal for prime-fourth groups of nilpotency class at most two

[G19](PRIME_FOURTH_CLASS_TWO.md) settles the G18 order-81 obstruction
with an explicit 14-path fair traversal and proves fair traversal for
every connected undirected Cayley graph on every group of order `p⁴`
of nilpotency class at most two (11 of the 15 groups of order `p⁴`
for each odd prime `p`). Deletion-lift mixing balances essential and
non-essential deletions without rank-polytope realizations, and parabolic
coset lifting handles non-normal essential subgroups. Lean
([PrimeFourthClassTwo.lean](PrimeFourthClassTwo.lean)) verifies the
mixing lemmas, index bounds, three-sector simplex mixing, and both
parabolic coset-lifting bijections.

## G18 — Three-color Cayley graphs on `H_p × C_p`

[G18](PRIME_FOURTH.md) proves fair traversal for every minimal
generating color set on `H_p × C_p` for odd primes `p`, including
mixed-coordinate generators. Lean checks the lifted profile bounds
and mixing. An order-81 four-color example prevents a direct reuse
of G17's abelian-block argument.

## G17 — Fair traversal on groups of order `p³`

[G17](HEISENBERG.md) proves fair traversal for every connected undirected
Cayley graph on a group of order `p³`, for every prime `p`. In the
Heisenberg group, splicing the zero-voltage lifts gives a Hamiltonian
path with many steps of one color. Deletion covers reduce to one
color outside a plane; mixing the spliced path with plane-block paths
balances arbitrary inside colors. Lean checks the coordinate path
ordering, joins, and residual mixing bounds.

## G16 — Cartesian products and a central lifting obstruction

[G16](NILPOTENT.md) proves fair traversal for Cartesian products of
finite vertex-transitive graphs with fair traversals. This covers
Cayley graphs with generators confined to already-covered direct
factors, including Cartesian Cayley graphs on powers of the order-eight
dihedral group. In the order-27 Heisenberg group, every Hamiltonian cycle
of the quotient by the center has zero voltage for the two standard
generators and their inverses. This obstructs the factor-group cycle
lift, not fair traversal. Lean checks the mixing weights and the
zero-voltage assertion.

## G15 — Generalized dicyclic Cayley graphs

[G15](DICYCLIC.md) proves fair traversal for every connected
undirected Cayley graph on a finite generalized dicyclic group,
including the dicyclic and generalized quaternion families. The
proof replaces the census profile search with two coset-block
families and checks the complementary ranks for the residual profiles.

## G14 — The vertex-transitive census at orders 32 and 40

Together with G13, this census gives fair traversals for **every
connected vertex-transitive graph of order 2 through 47**.

The connected Cayley cases were covered by G12 and G13. If a graph is
vertex-transitive and not Cayley, a minimal transitive subgroup of its
automorphism group cannot be regular. The graph is a union of that
subgroup's orbits on unordered pairs. TransGrp 3.6.5 supplies the
minimal transitive indices directly: 12033 at degree 32 (11982
nonregular) and 1963 at degree 40 (1949 nonregular). Degree 32 needs
the separate `trans32.tgz` data archive.

### Reduction by single-orbit deletions

For a fixed minimal transitive group, take a connected union of `k`
of its pair orbits. If deleting any one orbit leaves a connected
graph, all `k` deletions are proper spanning vertex-transitive
subgraphs and each edge is present in exactly `k−1 > 0` of them.
By induction on `k`, [SubgraphMixing.lean](SubgraphMixing.lean)
reduces the census to the unions with an **essential orbit**, one
whose deletion disconnects the graph.

[`search_vt_trans.py`](search_vt_trans.py) finds the reduced set by
enumerating possible proper components of the vertex 0. Such a
component is a block for the group. The stabilizer of a block is
transitive on its vertices, so a pair orbit is internal to it iff
its neighbors of 0 all lie in it. An orbit internal to a block is
therefore internal to every larger block containing it. Starting
from `{0}`, adding each boundary orbit in turn while retaining
all internal orbits enumerates all possible proper components:
to reach the component of a target union, whenever the current
component is smaller, choose a boundary orbit in the target union.
The added and retained orbits are all internal to the target
component, so the current component grows without overshooting.
A union is connected exactly when it uses a boundary orbit of
each such component. The code then keeps only connected masks
having a disconnected single deletion and removes isomorphic
duplicates with nauty. This yields 7662 representatives at order 32
and 11317 at order 40, including some Cayley graphs. All representatives
have exact path families, checked by replay against the orbital data.
No representative remains unresolved.

Longer sampling from thinned subgraphs was needed in the runs for
`T32.6806.558`, `T32.6806.559`, `T40.55.205705`, `T40.167.14734`,
`T40.167.20303`, and `T40.167.26318`. These IDs record the order,
TransGrp index, and orbital mask, with orbit bits in export order.

[Holt–Royle, Table 3](https://arxiv.org/abs/1811.09015) gives the
total numbers up to isomorphism, separately counting Cayley graphs.
A disconnected vertex-transitive graph is a disjoint union of copies
of one connected vertex-transitive graph of order a proper divisor.
Subtracting these cases gives:

| Order | All VT graphs | Connected VT graphs | Connected non-Cayley VT graphs |
| --- | ---: | ---: | ---: |
| 32 | 677402 | 677116 | 18162 |
| 40 | 13104170 | 13102946 | 48184 |

A disjoint union of isomorphic components is Cayley if its component
is Cayley (take a direct product with a cyclic group for the copies);
the components of a Cayley graph are Cayley on the subgroup generated
by its connection set.

### Reproduction

Install [TransGrp 3.6.5](https://www.math.colostate.edu/~hulpke/transgrp/)
and extract `trans32.tgz` under its package directory, so it contains
`dat32/trans32.grp`. With Python, pynauty and a C compiler:

```sh
cd programs/gillibert
cc -std=c11 -O3 -shared -fPIC search_dihedral_exact.c -o "$HOME/path-oracle.so"
for n in 32 40; do
  gap -q -b -T -c "LoadPackage(\"transgrp\");; SetInfoLevel(InfoPerformance,0);; Read(\"cayley_groups.g\");;
    Read(\"census_groups.g\");; ExportMinTransLibrary($n, MinimalTransitiveIndices($n));; QUIT;" \
    > "$HOME/trans$n.txt"
  python3 search_vt_trans.py "$HOME/trans$n.txt" --essential-only --bounded \
    --retry-thinning 1200 --oracle "$HOME/path-oracle.so" --certificates "$HOME/vt$n.jsonl"
done
```

Lean checks the general spanning-subgraph cover and the
[orbit-balance identity](OrbitBalance.lean), not the finite census.
The enumeration depends on TransGrp and nauty. The Python checker
recomputes the orbits from the certified automorphism generators,
checks each weighted Hamiltonian path, and checks the common
edge-orbit rate using integer arithmetic.

## G13 — Cayley graphs through order 47 and vertex-transitive graphs of orders 33–47 except 40

### Cayley graphs of orders 33–47

The G12 search ([search_irreducible_cayley.py](search_irreducible_cayley.py))
was run on every non-Iwasawa group of orders 33–47 that is not dihedral
(dihedral groups are covered by G8). The other orders in this range have
only Iwasawa or dihedral groups.

| Order | Non-Iwasawa, non-dihedral SmallGroup IDs | Unsplit orbits | Labeled unsplit sets |
| --- | --- | ---: | ---: |
| 36 | 1, 3, 6, 7, 9, 10, 11, 12, 13 | 11307 | 733576 |
| 39 | 1 | 23 | 1651 |
| 40 | 1, 3, 4, 5, 7, 8, 10, 12, 13 | 49804 | 4783260 |
| 42 | 1, 2, 3, 4 | 3317 | 92839 |
| 44 | 1 | 440 | 24046 |

All 64891 orbits got exact families, each checked under the full
automorphism group of its graph. With G8, G10, G11 and G12,
**every connected undirected Cayley graph of order at most 47 has a
fair traversal**.

### Non-Cayley vertex-transitive graphs of orders 33–46

TransGrp 3.6.5 lists the transitive groups of degrees 33–47. The census
of G12 was repeated for every degree from 33 to 46 except 40.
Testing every maximal subgroup is too slow at these degrees, so
`ExportMinTransFast` in [census_groups.g](census_groups.g) first discards
a group when it finds a proper transitive subgroup: an `n`-cycle, a random
subgroup with two generators, the derived subgroup, or a Sylow subgroup or
its normalizer. Random choices only affect the speed, since each discard
exhibits a transitive subgroup. Groups of order above `10¹²` that survive
are kept without the maximal subgroup test; a superset of the minimal
transitive groups still gives every orbital graph.

| Order | 33 | 34 | 35 | 36 | 38 | 39 | 42 | 44 | 45 | 46 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Graphs | 21 | 1143 | 22 | 24798 | 177 | 28 | 6527 | 9660 | 659 | 561 | 43596 |

All 43596 graphs got exact families; none is unresolved. Orders 37, 41, 43
and 47 are prime, so their vertex-transitive graphs are circulants.
Hence **every connected vertex-transitive graph with at most 47 vertices
and a number of vertices other than 32 or 40 has a fair traversal**.
This census omitted non-Cayley graphs at orders 32 and 40; G14 covers
those orders.

The search changes are speed only. The profile search first tries short
bounded searches, then mixes Hamiltonian paths of random subgraphs that
keep each edge orbit with its own density. This found families at once
for graphs on which the earlier searches ran for minutes. Each family is
checked as before.

To reproduce, install [TransGrp 3.6](https://www.math.colostate.edu/~hulpke/transgrp/)
and run the commands of G12 with `ExportIrreducibleGroups(33, 47)`,
`--skip 34,1 36,4 38,1 40,6 42,5 44,3 46,1` (the dihedral groups) and
`ExportMinTransFast(n)` in place of `ExportMinTrans(n)`. Add `--bounded`
to report graphs that need an unbounded search instead of waiting on them.

The census does not settle the general conjecture or the open
Left to Solve reduction.

## G12 — Splitting generating sets, Cayley graphs through order 32, and all vertex-transitive graphs through order 31

### The splitting reduction (Lean)

[SubgraphMixing.lean](SubgraphMixing.lean) proves, for any simple graph
`G` and finitely many subgraphs `H₁, …, H_r` of `G`: if every `Hᵢ` has
a fair traversal and every edge of `G` lies in the same positive number
`m` of the `Hᵢ`, then `G` has a fair traversal
(`Gillibert.hasFairTraversal_of_cover`). The proof scales the family of
`Hᵢ` by `P / cᵢ`, where `cᵢ` is its common edge count and `P = ∏ cⱼ`,
and adds the scaled families. Each edge is then used exactly `P·m`
times. Hamiltonian paths of a spanning subgraph are Hamiltonian paths
of `G`. The axioms are `propext`, `Classical.choice` and `Quot.sound`.

Call an inverse-closed generating set `S` of a group **split** if
`S = A ⊔ B` with `A` and `B` both inverse-closed generating sets.
Then `Cay(G,A)` and `Cay(G,B)` partition the edges of `Cay(G,S)`, so
the lemma with `m = 1` reduces `S` to `A` and `B`. By induction on
`|S|`, every connected Cayley graph on `G` has a fair traversal once
every **unsplit** generating set does. Split sets are closed upward, so
the unsplit sets form a down-closed family that a depth-first search
enumerates directly ([irreducible_sets.c](irreducible_sets.c)). The
search keeps one set per orbit of `Aut(G)` and checks that the orbit
sizes add up to the labeled count.

The reduction is general, but it does not give a general argument for
non-Iwasawa groups: every minimal generating set is unsplit (see the
graveyard).

### Cayley graphs of orders 22–32

GAP 4.11.1 with SmallGrp lists 59 non-Iwasawa group types of orders
22–32 (orders 23, 29 and 31 are prime and have none). For each type,
the search enumerates the unsplit connected generating sets up to
automorphisms and finds an exact fair family for each with the G11
profile oracle. The checker of G1 verifies every family under left
translations.

| Order | Non-Iwasawa SmallGroup IDs | Unsplit orbits | Labeled unsplit sets |
| --- | --- | ---: | ---: |
| 22 | 1 | 15 | 836 |
| 24 | 1, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14 | 3655 | 70137 |
| 26 | 1 | 23 | 1651 |
| 27 | 3 | 10 | 612 |
| 28 | 1, 3 | 532 | 26545 |
| 30 | 1, 2, 3 | 611 | 15242 |
| 32 | 40 types: 2, 5–15, 18–20, 22–35, 38–44, 46, 48–50 | 108070 | 9993838 |

All 112916 orbits got exact families; none is unresolved. The
families of later runs use the full automorphism group of the graph
as edge coloring, which can merge colors.

Together with G10 (Iwasawa groups) and G11 (orders at most 21), every
connected undirected Cayley graph of order at most 32 has a fair
traversal. This includes every Cayley graph on `S₄ = SmallGroup(24,12)`
and on `SL(2,3) = SmallGroup(24,3)`.

### Non-Cayley vertex-transitive graphs of orders 6–30

If a vertex-transitive graph is not a Cayley graph, then no transitive
subgroup of its automorphism group is regular. Take a minimal
transitive subgroup `M`. It is not regular, it has no transitive
maximal subgroup, and the graph is a union of orbits of `M` on
unordered vertex pairs. GAP's TransGrp library lists the transitive
groups of degree at most 30. The search keeps the non-regular groups
with no transitive maximal subgroup, forms every connected union of
pair orbits, and removes isomorphic duplicates with nauty
([search_vt_trans.py](search_vt_trans.py)). Every resulting graph,
Cayley or not, gets an exact fair family, checked under its full
automorphism group.

| Order | 6 | 8 | 10 | 12 | 14 | 15 | 16 | 18 | 20 | 21 | 22 | 24 | 26 | 27 | 28 | 30 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Graphs | 3 | 4 | 10 | 24 | 9 | 10 | 72 | 85 | 224 | 7 | 21 | 1340 | 205 | 27 | 454 | 1928 | 4423 |

All 4423 graphs got exact families; none is unresolved. Orders with no
non-regular minimal transitive group are omitted.

Orders 23 and 29 are prime and order 25 is the square of a prime, so
every vertex-transitive graph of these orders is a Cayley graph
(Marušič 1985). With G1 (all orders at most 19) and the Cayley census,
**every connected vertex-transitive graph with at most 31 vertices
has a fair traversal**. Order 32 is covered for Cayley graphs only:
GAP 4.11's TransGrp has no degree-32 groups.

To reproduce (GAP with SmallGrp and TransGrp, a C compiler, nauty):

```sh
cd programs/gillibert
cc -std=c11 -O3 -shared -fPIC search_dihedral_exact.c -o "$HOME/path-oracle.so"
cc -O3 irreducible_sets.c -o "$HOME/irreducible"
gap -q -b -c 'Read("cayley_groups.g");; Read("census_groups.g");; ExportIrreducibleGroups(22, 32);; QUIT;' > groups.txt
python3 search_irreducible_cayley.py groups.txt --oracle "$HOME/path-oracle.so" --enumerator "$HOME/irreducible"
for n in 6 8 10 12 14 15 16 18 20 21 22 24 26 27 28 30; do
  gap -q -b -c "Read(\"cayley_groups.g\");; Read(\"census_groups.g\");; ExportMinTrans($n);; QUIT;" > trans$n.txt
done
python3 search_vt_trans.py trans*.txt --oracle "$HOME/path-oracle.so"
```

The census does not settle the general conjecture or the open
Left to Solve reduction.

## G11 — The cyclic boundary and fair traversal on A4

### Which groups satisfy G10 for every generating set?

A finite group has the G10 cyclic coset factorization for every
generating set if and only if it is an **Iwasawa group**: all pairs of
subgroups permute as sets. In fact it suffices to test all pairs of
cyclic subgroups. To see this, write each subgroup as the union of its
cyclic subgroups and distribute the set product over the unions.

If all subgroups permute, the product `⟨ps⟩H` is a subgroup containing
`H` and `s` and contained in `⟨H,s⟩`, giving G10. Conversely take
`S = G \ {1}` and `p = 1` in G10. Every subgroup `H` is generated
by a subset of this `S`. For every `s ≠ 1`, the equality
`⟨s⟩H = ⟨H,s⟩` makes the product a subgroup, so taking inverses
gives `⟨s⟩H = H⟨s⟩`. This characterizes the groups for which
the condition is automatic, not which particular generating sets
meet it. For a fixed generating set, testing only `p = 1` is not
enough: in `S₃`, a 3-cycle `s` and a transposition `p` pass the
`p = 1` tests, but `⟨ps⟩⟨p⟩` has size four, not six.

For example, the two cyclic subgroups generated by `(12)` and
`(23)` in `S₃` have a product of size four, not six. This is the
first failure, followed by the dihedral groups of orders eight and
ten (already covered for fair traversal by G8). The obstruction
also occurs in nilpotent groups, e.g. the dihedral group of order
eight. The name and finite-group structure are discussed in
[Schmidt, *Subgroup Lattices of Groups*, Ch. 2](https://doi.org/10.1515/9783110868647).

### Small-group census

GAP 4.11.1 with SmallGrp finds 446 failures of the universal G10
condition among 585 group types of orders 2–64. At orders at most
21, the failing types and fair families found are:

| Order | Failing GAP SmallGroup IDs at that order | Certified automorphism orbits |
| --- | --- | ---: |
| 6 | 1 | 5 |
| 8 | 3 | 16 |
| 10 | 1 | 16 |
| 12 | 1, 3, 4 | 126 |
| 14 | 1 | 51 |
| 16 | 3, 4, 7, 8, 9, 11, 13 | 1434 |
| 18 | 1, 3, 4 | 566 |
| 20 | 1, 3, 4 | 1644 |
| 21 | 1 | 51 |

The search enumerates one representative per group-automorphism
orbit of inverse-closed generating sets (distinct orbits can
still give isomorphic uncolored graphs). It found 3909 families,
covering 74334 labeled generating sets on the 21 failing group
types, with none unresolved. The oracle searches for prescribed
profiles; the mixture is rational and the checker independently
checks the Hamiltonian property and equal positive edge coverage
under left translations using integer arithmetic. Together with
G10, this certifies all connected undirected Cayley graphs through
order 21.

From the repo root (requires GAP with SmallGrp and a C compiler):

```sh
cc -std=c11 -O3 -shared -fPIC programs/gillibert/search_dihedral_exact.c -o "$HOME/path-oracle.so"
python3 programs/gillibert/search_small_cayley.py --oracle "$HOME/path-oracle.so"
```

Use `--path-order 0` to rerun only the GAP classification without
compiling the oracle. The witness printed with each group is
`[|H|, |C|, |CH|, |⟨H,C⟩|]` for a nonpermuting cyclic pair.

### Mixing fair families on overlapping spanning subgraphs

Suppose the edge set of a spanning graph is partitioned into
`I, J₁, …, Jₘ` and the spanning subgraphs on `I ∪ Jⱼ` all have
fair traversals. If `m > 1`, also suppose the spanning subgraph on
`J = ⋃ⱼ Jⱼ` has a fair traversal. Normalize the multiplicities
of each fair family by its common positive edge count. Then the
sum of the first `m` families covers each edge in `I` exactly `m`
times and each edge in `J` once. Add `m−1` copies of the normalized
family on `J` and clear denominators to get a fair traversal on
the full graph. For `m = 1` the first family already suffices.

### Every connected undirected Cayley graph on A4 is fair

An undirected color is an inverse pair, with involutions counted as
singletons. There are three involution colors and four 3-cycle colors.
Left translation is transitive on each color, with 6 edges per
involution color and 12 per 3-cycle color. Thus it suffices to mix
path profiles in these proportions using rational weights, clear
denominators and take all left translates.

Use permutation composition from right to left, and set
`a = (123)`, `b = (12)(34)`, `c = (124)`. The table gives
Hamiltonian paths starting at the identity, by successive **right**
multiplication; uppercase denotes inversion. The words are checked
in [test_small_cayley.py](test_small_cayley.py).

| Colors | Word | Profile |
| --- | --- | --- |
| `a,b` | `aabaabAAbaa` | `(8,3)` |
| `a,b` | `aababaabaab` | `(7,4)` |
| `a,c` | `aacaacaaCaa` | `(8,3)` |

Conjugation in `S₄` acts as automorphisms of `A₄`. The 3-cycle
colors are identified by their fixed points, so any two distinct
ones are conjugate to `a,c`, and an automorphism swaps the two.
The stabilizer of the color `a` is transitive on the three
involutions (already conjugation by `a` cycles them).

- **Only 3-cycle colors.** Connectivity requires at least two.
  Each pair has a fair family: average the third path in the table
  with its color-swapped path and translate. Normalize these
  families and sum over all pairs to get equal coverage.
- **One 3-cycle color and `r ≥ 1` involution colors.** The target
  total involution count per path is `11r/(r+2)`, divided equally
  among its `r` colors. The first row, chosen uniformly over the
  involution colors via conjugation, has total 3. For `r = 1`,
  the second row gives total 4. For `r ≥ 2`, the involutions
  generate the normal Klein four subgroup. Traverse its three
  cosets in succession, with two joins using the chosen 3-cycle.
  Within each coset choose a translated Hamiltonian path of the
  involution subgraph starting at the entry vertex, with its
  colors balanced on average (permute the chosen involutions by
  automorphisms of the Klein four group). The 3-cycle advances in
  the quotient regardless of the endpoint. This gives total 9
  and equal mean counts per involution color. In every case the
  two totals bracket `11r/(r+2)`, so a rational convex mix gives
  the desired profile.
- **Both types with several 3-cycle colors.** Apply the spanning
  subgraph mixing rule with `I` the involution colors and one
  `Jⱼ` per 3-cycle color.

The exact rank polytope does *not* extend even to the undirected
two-color graph on `A₄`; see the
[matching obstruction](GRAVEYARD.md#an-a4-matching-cannot-saturate-its-rank-bound).
[ProfileConvexHull.lean](ProfileConvexHull.lean) proves the abstract
convex-hull step from G10 (both inclusions). Its hypothesis is one
profile saturating all prefix inequalities for every ordering; it
does not formalize that such profiles exist for arbitrary Cayley
graphs, or the rational coefficient and translation steps.

## G10 — Cyclic coset factors, from circulants to nonabelian groups

Let `G` be a finite group of order `n ≥ 2` and let `S ⊆ G \ {1}`
generate it, not necessarily with inverses in `S`. Write `⟨a⟩H` for
the set of products `a^j h` with `j ∈ ℤ` and `h ∈ H`. Assume
```text
⟨H, s⟩ = ⟨ps⟩H
for every H generated by a subset of S, p ∈ H, and s ∈ S.
```
Then the convex hull of the directed Hamiltonian path profiles is exactly
```text
x ≥ 0,   x(S) = n−1,   x(T) ≤ n − [G : ⟨T⟩] for every T ⊆ S.
```
A profile counts the steps of each right generator `s`, i.e. arcs
`u → us`. In particular there is a finite multiset with equal positive
coverage of every directed arc. For inverse-closed `S` this gives a
fair traversal of the undirected Cayley graph.

This includes every finite abelian group (hence every connected
circulant), and more generally every finite group in which every
subgroup permutes with every cyclic subgroup: if
`⟨ps⟩H = H⟨ps⟩` then their product is a subgroup containing both
`H` and `s`, and is contained in `⟨H,s⟩`. In particular this applies
to finite groups with permutable subgroups, not only Dedekind groups.
The abelian case is already known, including in
[Lean](https://github.com/Georgesfrance/gillibert-conjectures/blob/main/fair-traversal/strong-products-prime-square/lean/FairAbelianCayley.lean).
The argument adapts [Master's Dedekind-group construction](https://github.com/pmaster/math-notes/blob/e78d2222a14683c2e82893832f006c41f81e1b92/notes/fair-hamiltonian-paths/proof.md)
by replacing the quotient group with powers representing left cosets.

### Coset factors and the profile bounds

Start at `1` and add the generators in any order. At a step let
`P` be the path through the previous subgroup `H`, starting at `1`
and ending at `p`. Set `a = ps`, where `s` is the next generator,
and let `q` be the least positive integer with `a^q ∈ H`. The left
cosets `a^i H` for `0 ≤ i < q` are distinct: equality for `i < j`
would put `a^(j−i)` in `H`. They cover `⟨H,s⟩` by the product
hypothesis, since every integer exponent reduces modulo `q` within
the same left coset. Concatenate the translated paths `a^i P` in
that order. The join from `a^i p` to `a^(i+1)` uses the right
label `s`. This works without normality or inverse steps, and includes
`q = 1`. [CyclicCosetBlocks.lean](CyclicCosetBlocks.lean) checks the
permutable subgroup product, the transversal, and the directed block
step (including conversion to a Mathlib Cayley-graph Hamiltonian walk).
The convex-hull step is checked abstractly in
[ProfileConvexHull.lean](ProfileConvexHull.lean); the fair-family
assertion is a paper proof.

For each prefix `T`, the eventual path has `[G : ⟨T⟩]` translated
blocks of the path at that stage, each supplying `|⟨T⟩|−1` prefix
edges. Later joins use labels outside `T`. On the other hand every
Hamiltonian path visits all `[G : ⟨T⟩]` left cosets; at least
`[G : ⟨T⟩]−1` steps must change cosets and cannot have labels in
`T`. Thus all profiles obey the stated inequalities and the block
path saturates them at every prefix of the chosen order. Sort any real
linear objective in decreasing order of its coefficients. Summation by
parts against the prefix bounds shows that this block path attains at
least the objective value of any feasible `x`, including when weights
are negative since the full sum is fixed. Separation gives the claimed
convex hull.

Put `d = |S|`. The uniform target has `x_s = (n−1)/d`. For a proper
subset `T`, write `t = |T|` and `h = |⟨T⟩|`. Both `d` and `h`
are at least `t+1`. Hence `(n−1)t/d ≤ nt/(t+1) ≤ n−n/h`;
the full set has equality. A minimum-support convex representation
uses affinely independent profiles, so its coefficients are rational
by solving a rational linear system. Clear denominators and include
every left translate of each path. Each occurrence of a label
translates to each arc of that label exactly once. The total label
counts were equal and positive, so all arcs now have equal positive
multiplicity. For inverse-closed `S` each edge has two orientations,
even for involutions, and a Hamiltonian path cannot contain both.

### A nonnormal example and small circulants

The group `C₉ ⋊ C₃` with product `(a,b)(c,d) = (a+4^b c,b+d)`
(coordinates modulo 9 and 3) has permutable subgroups. Elements of
order dividing 3 are exactly the pairs with `3 | a`, since
`(a,b)³ = (3a,0)`. They form an abelian subgroup. Any subgroup of
order at least 9 is normal (index at most 3 in a 3-group); smaller
subgroups lie in that abelian subgroup and permute with one another.
The order-three subgroup generated by `(0,1)` is not normal:
conjugation by `(1,0)` sends `(0,1)` to `(6,1)`.

Run `python3 programs/gillibert/check_cyclic_cosets.py` to check
every connected circulant color order at orders 2–10 against the
prefix formula, and to compare integral rank-feasible color profiles
with all actual profiles. No undirected integral hole occurs in that
range, but the analogous directed integer claim already fails
([graveyard](GRAVEYARD.md#integral-rank-feasibility-does-not-force-a-directed-path)).
The checker also independently enumerates the subgroups in the
order-27 example and tests the cyclic-product condition.

## G1 — Exact census certificates

Every connected vertex-transitive graph on 2–19 vertices, and every
connected **cubic** vertex-transitive graph on at most 60 vertices, has a
fair Hamiltonian traversal. The ranges refer to the complete published
censuses linked in [LITERATURE.md](LITERATURE.md); this computation verifies
each listed positive case, not the completeness of the source classifications.

| Census | Graphs verified | One edge orbit | Certificates with multiple seed paths |
| --- | ---: | ---: | ---: |
| McKay–Royle, with Skiena labels, orders 2–19 | 959 | 100 | 846 |
| Potočnik–Spiga–Verret, with Guo labels, cubic orders 4–60 | 257 | 24 | 232 |

The two sweeps overlap in 24 cubic graphs, so the union covers 1,192
isomorphism classes. The search used nauty's automorphism generators to
classify edge orbits. The exact verifier does not need to trust that the
supplied generators give the full automorphism group.

### Certificate

Let `E_i` be the edge orbits under the subgroup `A` generated by the supplied
automorphisms. A seed path `P_j` with positive integer multiplicity `a_j`
contributes `a_j |P_j ∩ E_i|` to the count for orbit `i`. The checker verifies
each generator, vertex transitivity, each Hamiltonian path, and that the
weighted orbit counts divided by `|E_i|` are the same positive rational
number. It checks the ratios by integer cross multiplication.

To expand the certificate, take `a_j` copies of `g(P_j)` for every
`g ∈ A` and every `j`, including repeats. All edges of `E_i` occur equally
often by the group action. The expanded total in `E_i` is `|A|` times
its seed count, so the common rate across orbits makes the whole family
fair. [OrbitBalance.lean](OrbitBalance.lean) proves this numerical
orbit-averaging identity for finite group actions. It does not formalize
the census parsers or verify the JSONL certificates in Lean.

The search builds an LP on the distinct orbit count vectors it discovers.
Its target in orbit `i` is `(n-1)|E_i|/|E|`. For each candidate support,
rational elimination recovers the coefficients, then clears denominators.
Two order-60 cubic cases missed by the initial bounded path sampler were
certified using a cycle MILP: add a dummy vertex, fix one of its incident
edges, and cut disconnected cycles until a Hamiltonian cycle gives a seed
path. No floating-point feasibility or infeasibility is used as evidence.

### Reproduce

From the repository root, fetch the two pinned source inputs and verify the
checked-in [certificates](certificates.jsonl). The checker uses only Python's
standard library and verifies the SHA-256 of both inputs.

```sh
data="$HOME/gillibert-census"
mkdir -p "$data"
curl -fL 'https://raw.githubusercontent.com/kguo-sagecode/cubic-vertextransitive-graphs/68c592d4790ab1737f04d86d3102c4999bbc6c09/cubicvt4-300g6.txt' -o "$data/cubicvt4-300g6.txt"
curl -fL 'https://www3.cs.stonybrook.edu/~skiena/combinatorica/graphs/graphs.tar.gz' -o "$data/skiena.tar.gz"
python programs/gillibert/check_census.py "$data" programs/gillibert/certificates.jsonl --cubic-max 60 --general-max 19
python -m unittest discover -s programs/gillibert
```

To rerun the search, install `pynauty==2.8.8.1` and `scipy==1.18.1`
and use:

```sh
python programs/gillibert/search_census.py "$data" "$data/regenerated.jsonl" --cubic-max 60 --general-max 19
python programs/gillibert/check_census.py "$data" "$data/regenerated.jsonl" --cubic-max 60 --general-max 19
```

For the Lean lemma, run `lake env lean /absolute/path/to/OrbitBalance.lean`
in a Lean 4.33.1 Mathlib project, such as the Left to Solve Formal Conjectures
checkout. The printed axiom list contains only standard Lean axioms.

This is a finite result; it does not settle the conjecture or its
unrestricted Left to Solve reduction R1.H2.

## G3 — Reflection-generated dihedral Cayley graphs

Let `n ≥ 2`, let `S ⊆ ℤ/nℤ` have at least two elements, and take the
Cayley graph of the dihedral group of order `2n` with reflections
`{r^a s : a ∈ S}` and no rotation generators. If there is a permutation
`σ` of `S` such that `a - σ(a)` is a unit modulo `n` for every `a`,
the graph has a fair traversal. In particular, this proves fair
traversal for **all connected reflection-only dihedral Cayley graphs of
order `2p` with `p` prime**: connectedness requires at least two
reflections, and any cyclic permutation of them meets the unit condition.
For powers of two the condition also holds whenever `S` contains equally
many even and odd residues, by a pairing between the two parity classes.

**Proof.** Label vertices by left vertices `L_x = r^x` and right
vertices `R_y = r^y s`, with indices modulo `n`. The edges of color
`a` form the matching `L_x R_(x+a)` as `x` ranges over all residues.
For two colors `a,b` with unit difference `d = a - b`, alternate from
`L_(jd)` to `R_(jd+a)` by color `a`, then to `L_((j+1)d)` by
color `b`. For `j = 0,…,n-1` this visits each vertex once before
returning to `L_0`. It is a Hamiltonian cycle containing both matchings
in full.

For each `a ∈ S`, take this cycle for `(a,σ(a))` and delete each
of its `2n` edges in turn. Keep repetitions, including when a
2-cycle of `σ` indexes the same Hamiltonian cycle twice. Each edge of
color `c` appears in the cycles indexed by exactly `c` and
`σ⁻¹(c)`, distinct because a unit difference is nonzero. Each of
these cycles contributes `2n - 1` paths containing the edge. Thus the
multiset has exactly `2n|S|` Hamiltonian paths and covers each edge
exactly `4n - 2` times.

[ReflectionPairs.lean](ReflectionPairs.lean) checks the vertex-order
bijection, both alternating edge equations, and the exact deletion
count on edges indexed by left endpoint and color. Run
`lake env lean /absolute/path/to/ReflectionPairs.lean` in the same
Lean/Mathlib project as G1. The dihedral graph identification and the
interpretation of cycle deletions as Hamiltonian walks are in the proof
above, not expressed using Mathlib's graph API. The result is a
subclass theorem, not a proof of R1.H2.

## G4 — Mixed dihedral generators with unit rotations

Let `n ≥ 3`. Consider the Cayley graph of the dihedral group of order
`2n` with a nonempty inverse-closed set of nonidentity rotations and a
nonempty set of reflections. Let `k` count the rotation generators up to
inversion and let `l` count the reflections. Suppose every rotation
exponent is a unit modulo `n`. Then the graph has a fair traversal if
either:

- `(n − 1)l ≤ 2nk` (in particular, if `l ≤ 2k`); or
- the reflection exponents admit a permutation with unit differences as
  in G3.

In particular, **every connected Cayley graph of a dihedral group of
order twice a prime has a fair traversal**, including mixed generators.
For an odd prime all nonzero exponents are units. A connected graph
must have a reflection; one reflection satisfies the first condition,
and two or more satisfy the second by cyclically permuting their
exponents. G3 covers the reflection-only case. For the prime two, the
group is Klein four, and every connected simple Cayley graph is a
4-cycle or a complete graph. Both admit a Hamiltonian path and are
edge-transitive, so averaging any such path is fair.

### Proof

Write the vertices as `(x,b)` with `x ∈ ℤ/nℤ` and `b ∈ {0,1}`.
The rotation of step `d` gives edges of difference `±d` in each
layer. The reflection of exponent `a` joins `(x,0)` to `(x+a,1)`.
Left translations preserve these generator classes and act transitively
on each. For example, in these coordinates they are generated by
simultaneous shifts and by `(x,b) ↦ (−x,1−b)`. A rotation class has
`2n` edges since `d` is a unit and `n ≥ 3`; a reflection class has
`n` edges. Thus after averaging over left translations we need the
same total weight per rotation class, the same total per reflection
class, and a ratio of `2:1` between those two per-class totals.

For every pair of a rotation class `±d` and a reflection `a`, take
the row path. It traverses `(id,0)` for `i = 0,…,n−1`, then
`(id+a−d,1)` for `i = 0,…,n−1`. The join goes from `(−d,0)` to
`(a−d,1)`, a reflection edge. Since multiplication by `d` is a
bijection, this is a Hamiltonian path with one reflection edge and
`2n−2` rotation edges. The uniform distribution over these `kl`
paths treats every class of a given type equally.

For the first condition, use a second uniform distribution over the
same pairs. In column `i` visit `(id,0)` and `(id+a,1)`, taking
them in that order for even `i` and in reverse order for odd `i`.
Consecutive columns meet in the same layer at difference `d`.
This zigzag is Hamiltonian and uses `n` reflection edges and
`n−1` rotation edges. For the second condition, take the fair
reflection-only distribution from G3 instead. It has `2n−1`
reflection edges per path and uses all reflection classes equally.

Set `t = 2n−1` and `D = 2k+l`. The target reflection count per
path is `tl/D`. It is at least one because `D ≤ t` and `l ≥ 1`.
For the zigzag it is at most `n` exactly when `(n−1)l ≤ 2nk`;
for the reflection-only distribution it is at most `t`. In either
case write `h` for that second profile's reflection count and mix the
two distributions with weights `u = Dh−tl` and `v = tl−D`.
These are nonnegative and sum to `D(h−1) > 0`. The weighted
reflection total is `tl(h−1)`; the rotation total is
`2kt(h−1)`. Dividing by the respective numbers of classes gives
the required `2:1` ratio. Average the mixture over left translations
and clear denominators to obtain a nonempty finite multiset with
positive equal edge counts.

[MixedGenerators.lean](MixedGenerators.lean) checks the two bijective
orders and their edge steps, the target bounds, and the integer mixing
identities. [ReflectionPairs.lean](ReflectionPairs.lean) checks the G3
ingredients; [OrbitBalance.lean](OrbitBalance.lean) checks the abstract
averaging identity.

[DihedralTraversal.lean](DihedralTraversal.lean) proves the graph-level
theorem `Gillibert.dihedral_fairTraversal_prime` for Mathlib's
`SimpleGraph.mulCayley S` on `DihedralGroup p`, with a positive common
edge count for a nonempty, finite family of Hamiltonian walks. Its
composite-order theorems cover G3 and both G4 mixing conditions. The
formal proof counts both orientations of each generator class before
averaging over left translations. This accounts for involutions without
a separate Klein-four proof. For the high reflection profile it takes
one path per ordered pair `(a, σ(a))`, omitting the last edge of color
`σ(a)`; summing over the permutation already balances both colors.

From a Lean 4.33.1 Mathlib project, set `src` to the absolute
`programs/gillibert` path and compile the two imports to a build directory:

```sh
build="$HOME/gillibert-olean"
mkdir -p "$build"
for f in MixedGenerators ReflectionPairs; do
  lake env lean -DwarningAsError=true --root="$src" -o "$build/$f.olean" "$src/$f.lean"
done
LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true "$src/DihedralTraversal.lean"
lake env lean -DwarningAsError=true "$src/CosetBalance.lean"
```

## G5 — Dihedral coset-prefix paths

Every connected dihedral Cayley graph is fair if all its rotation
generators have odd order, or if it has exactly one reflection
generator. In particular this covers **all odd rotation orders** and
**all reflection-only connected dihedral Cayley graphs**, at arbitrary
rotation order. The latter does not require a G3 pairing.

### The prefix criterion

Discard the identity and close the generating set under inverses.
Give each inverse class one real weight and order the classes by
nonincreasing weight. Let `H_j` be the subgroup generated by the first
`j` classes. If a Hamiltonian path visits every left coset of every
`H_j` in a single block using only prefix generators inside each
block, it uses `N − N/|H_j|` prefix edges, where `N` is the group
order: each block contributes `|H_j|−1` prefix edges and joins
between blocks cannot use prefix generators.

For the vector of uniform edge usage, the target cumulative count is
`(N−1)d_j/d`, where `d` is the total number of nonidentity generators
after inverse closure and `d_j` counts these generators in the prefix.
This follows by counting incidences at vertices: each class's number
of edges is `N/2` times its degree contribution. For a proper prefix,
`d_j ≤ |H_j|−1` and `d ≥ d_j+1`, so
`d_j/d ≤ (|H_j|−1)/|H_j|`. Thus every prefix count in the path dominates
its target. [CosetBalance.lean](CosetBalance.lean) checks this inequality
in natural-number form. At the full prefix both totals are `N−1`.

Summation by parts now makes the path's weight at least the weight of
the uniform target: multiply each proper prefix inequality by the
nonnegative difference of the two consecutive class weights, then add
the last weight times the common total. If every ordering has such a
path, no linear functional strictly separates the target from the
convex hull of the path count vectors. The resulting convex
combination can be chosen rational: take a minimal support, whose
vectors are affinely independent, and solve the rational linear system.
Clear denominators and average the resulting multiset over left
translations, which are transitive within each inverse class. This
gives positive uniform multiplicity on every edge. The prefix method
is also used in [Master's abelian and Dedekind case](https://github.com/pmaster/math-notes/blob/e78d2222a14683c2e82893832f006c41f81e1b92/notes/fair-hamiltonian-paths/proof.md).

### Constructing the path

Start with the trivial subgroup and its one-vertex path. At each
enlargement of the subgroup, visit the new left cosets in sequence,
using in each coset a left-translated copy of the previous path that
starts at the entry vertex. This preserves all earlier coset blocks.
A generator already in the subgroup needs no enlargement.

- **Adding a rotation** `t`: the new cosets are `t^j H` with cyclic
  indices. From any endpoint `t^j h`, right multiplication by one of
  `t,t⁻¹` moves to `t^(j+1) H`, because conjugation by `h` preserves
  or inverts `t`. These joining edges preserve the vertex layer
  (rotation or reflection).
- **Adding the first reflection**: the previous subgroup consists of
  rotations, so there are two cosets. Join them by the new reflection
  and obtain opposite-layer endpoints.
- **Adding another reflection** `s`: fix a reflection `s₀` already in
  `H` and put `t = s s₀`. The new cosets are again `t^j H`. The
  `s` edge out of `t^j h` changes the coset index by `+1` if `h`
  is a rotation and `−1` otherwise, and flips the layer. If the
  previous path has opposite-layer endpoints, each new block's exit
  therefore has the same layer as the preceding exit. Follow this
  fixed direction until every coset is visited. With `q` blocks
  the path flips layer an odd number of times: each block flips
  once modulo two and each of the `q−1` joins flips once.

If every rotation generator has odd order, the rotation-enlargement
index divides the order of the new generator, so it is odd. Concatenating
an odd number of opposite-endpoint blocks with layer-preserving joins
maintains opposite endpoints. Thus the reflection step is always
available. If there is just one reflection, no later join needs the
opposite-endpoint condition, so rotation-enlargement indices are
unrestricted. The cyclic version of the argument (only the rotation
step) gives the same prefix criterion for connected circulants.

This coset construction and the separation step are a paper proof,
not a Lean theorem about actual graphs.

## G6 — Mixing whole rotation and reflection subgraphs

Consider a mixed connected dihedral Cayley graph of order `2n` whose
rotations generate the full cyclic rotation subgroup. Let `H` be the
subgroup generated by its reflections, of order `2m`, and put
`q = n/m`. If each rotation generator projects to a generator of the
cyclic quotient of rotation order `q` (no restriction for `q = 1`),
the graph is fair. This includes **all mixed graphs with only unit
rotation exponents**, without either additional condition of G4.

For the low profile, take a fair Hamiltonian path family in the
rotation circulant, as supplied by the cyclic prefix construction.
For each path and each reflection exponent `a`, run the path in the
left layer and its translated reverse in the right layer, joining the
two copies by color `a`. This uses one reflection edge. Each rotation
class's mean count is proportional to its size, and all reflection
classes have equal mean count.

For the high profile, take a fair reflection-only family in `H` by G5.
For any chosen rotation class, its projection generates the cyclic
quotient of rotations by the rotations of `H`, so the rotation step
from the G5 construction joins translated path copies across all
`q` cosets. For each resulting path, all `q−1` joins have the chosen
rotation color and every block has the same reflection profile as
the seed in `H`. Choose the rotation class with multiplicity two
for a non-involution and one for an involution. These multiplicities
are proportional to the rotation edge orbit sizes. The high profile
therefore also treats each type proportionally and has reflection
count `h = 2n−q`.

If `d_R` is the rotation contribution to the degree and `l` the
number of reflections, the target reflection count is
`(2n−1)l/(d_R+l)`. It is at least one by the simple graph degree
bound. It is at most `h` because this is equivalent to
`(q−1)l ≤ d_R(2n−q)`, which follows from `l ≤ m`, `d_R ≥ 1`, and
`(q−1)m ≤ q(2m−1)`. Mix the low and high profiles with rational
weights to hit the target, average by left translations, and clear
denominators. This proves G6 on paper.

## G7 — Small composite orders

[The dihedral search](search_dihedral.py) enumerates inverse-closed
generator sets without the identity, up to automorphisms
`(d,a) ↦ (ud,ua+b)` for unit `u` and arbitrary `b`. It keeps a set
exactly when the rotation exponents and all differences from one
reflection exponent generate the full rotation subgroup. For each
representative it looks for an integer mixture of Hamiltonian path
profiles and checks the resulting family with the exact orbit
checker. A missed representative is not a counterexample.

To rerun with SciPy 1.18.1, use
`python programs/gillibert/search_dihedral.py --min 4 --max 12`.

The default budget is 144 path searches per representative. The
paper results can certify inputs missed at that budget, and the table
does not use sampling failures as evidence of impossibility.

| Rotation order | Connected representatives | Found by the sampler | Covered by G5 or G6 |
| ---: | ---: | ---: | ---: |
| 4 | 16 | 16 | 12 |
| 6 | 87 | 87 | 68 |
| 8 | 280 | 272 | 202 |
| 9 | 258 | 234 | 258 |
| 10 | 1,256 | 967 | 1,139 |
| 12 | 8,480 | 3,268 | 6,843 |

The combination of G5, G6, and checked families covers every case
through rotation order ten. To reproduce the extra search for eight
and ten, retry missed representatives outside G5 and G6 with 1,024
attempts and the original seed. The last two order-ten representatives
are `((5,), (0,1,2,3,4,5,6,7,8,9))` and
`((1,2,3,4,5), (0,2,4,6,8))`. In the call to `family`, use 400
attempts and seed tuples `(n,r,f,0)` and `(n,r,f,1)`, respectively,
instead of `(n,r,f)`.

At rotation order 12, the default search certified 3,268 representatives,
accounting for 100,666 of the 260,928 connected generator sets before
quotienting by automorphisms. The union of that search and G5/G6 leaves
526 representatives not certified. A targeted 1,024-attempt retry
certified another 161, leaving 365. The subsequent exact search certified
**all 1,637 representatives outside G5/G6**, including those 365. Together
with the paper cases this covers all 8,480 representatives (260,928
connected generator sets). No counterexample was found.

The exact search starts with rounded profiles. Its fallback tests integer
profiles of length `2n−1` by backtracking and solves the mixture problem
over the rationals. Left translation permits fixing the first vertex at
the identity. A profile can be skipped under a current dual vector only
if its score is nonpositive. Before reporting a separator the search
revisits such skips under the final dual vector. The optional bounded
passes only affect search order, not the conclusion. The Python checker
reconstructs the edge orbits from translations and reads the path
multiplicities independently of the search oracle.

```sh
src=programs/gillibert
gcc -std=c11 -O3 -fPIC -shared "$src/search_dihedral_exact.c" -o "$HOME/gillibert-exact.so"
python "$src/search_dihedral_exact.py" 12 --search "$HOME/gillibert-exact.so" --output "$HOME/order12.jsonl"
python "$src/search_dihedral_exact.py" 12 --check "$src/dihedral_order12_certificates.jsonl"
```

The same search with `--max-degree 5` certified the residual cases at
rotation orders 16 and 20:

| Rotation order | Connected representatives of degree ≤ 5 | Covered by G5/G6 | Exact certificates |
| ---: | ---: | ---: | ---: |
| 16 | 158 | 108 | 50 |
| 20 | 328 | 234 | 94 |

[DihedralCertificates.lean](DihedralCertificates.lean) turns a checked
list of seed paths and weights into `FairTraversal` for the actual
Mathlib Cayley graph, by averaging left translations. The converter
generates small batches of `decide` proofs from the JSONL data; the kernel
checks each batch. The representative enumeration and the G5/G6
classification are not part of these Lean theorems.

From the Lean/Mathlib project used in G4, with the same absolute `src`
and `build` paths:

```sh
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for f in DihedralTraversal DihedralCertificates; do
  lake env lean -DwarningAsError=true --root="$src" -o "$build/$f.olean" "$src/$f.lean"
done
python "$src/write_lean_certificates.py" "$src/dihedral_order12_certificates.jsonl" "$build/Order12.lean"
lake env lean -DwarningAsError=true "$build/Order12.lean"
```

## G8 — All connected dihedral Cayley graphs

Every finite connected dihedral Cayley graph has a fair traversal,
including **all even rotation orders**. We give a paper proof. It uses
G5 for cyclic and reflection-only subgraphs, not G5's nested coset
construction on the full mixed graph. At rotation order one the
connected graph is just a single edge.

### A profile polytope for the subgraphs

Let a cyclic Cayley graph or a reflection-only dihedral Cayley graph be
connected on a group of order `s ≥ 2`. A color means an inverse class.
Write `J_A` for the subgroup generated by a set of colors `A`. A
nonnegative vector of rational edge counts, summing to `s−1`, occurs as
the mean profile of a rational family of Hamiltonian paths if
```text
x(A) ≤ s − s/|J_A|  for every set of colors A.
```
Indeed, sort the colors by any real linear functional. G5 supplies a
path that saturates the displayed bound at every prefix of that order.
Summation by parts gives a path whose score is at least the score of
`x`. Separation and rationality then give the family as in G5. In
normalized coordinates (sum one), the condition on the complementary
set of colors is
```text
x_normalized(Aᶜ) ≥ (s/|J_A|−1)/(s−1).
```
It suffices to consider nonempty proper `A`.

### Two types of coset paths

Let `N=2n`. After removing the identity and taking inverse closure,
let `d` count the rotations (two per non-involution class, one for the
rotation involution) and let `l` count the reflections. The
reflection-only and one-reflection cases are G5, so assume `d≥1` and
`l≥2`. The rotations generate a cyclic subgroup `K` of order `m`,
and the reflections generate a dihedral subgroup `H` of order `h`.
Set `a=N/m` and `b=N/h`, the respective numbers of left cosets. In
particular `d≤m−1` and `l≤h/2`.

- **Rotation blocks.** Take a Hamiltonian path in the dihedral
  quotient by the normal subgroup `K`, using only the projected
  reflections. This quotient graph is connected. Take a fair family
  by G5 (for the quotient of order two use its one edge). Lift each
  edge by choosing uniformly among the reflections with that image.
  In each `K`-coset run a translated copy of a path in the rotation
  circulant, starting from the entry vertex. Any chosen lift is
  available at the exit vertex and lands in the required next coset.
  The resulting paths have `N−a` rotation edges and `a−1` reflection
  joins. Let `u_i` be the mean count of reflection color `i` among
  the joins. Each `u_i≤(a−1)/2`: if `a>2` the connected quotient has
  at least two reflection colors, with equal mean counts, and if
  `a=2` the one join splits evenly among the `l≥2` lifts.
- **Reflection blocks.** The left `H)-cosets are indexed by
  `ℤ/bℤ` via rotation powers. The rotations project to steps of a
  connected circulant on these indices: the reflections preserve the
  cosets, and rotation steps can be taken with either sign, even
  when the exit vertex is a reflection (see G5). Follow a circulant
  Hamiltonian path and run a translated copy of a reflection-only
  path inside each block. This gives `N−b` reflection edges and
  `b−1` rotation joins. Let `v_i` count the joins of rotation class
  `i`. If there is a rotation involution, omit it from the joining
  path whenever the other rotation steps still connect the
  circulant. Otherwise the other steps generate a subgroup of index
  two there, so use the involution exactly once between the two
  components. If these components are singletons their block-index
  paths are trivial. When `b=1` there are no joins.

The internal path profile in either construction is freely
selectable from the corresponding subgraph polytope above. For each
visit to a coset, left translation takes the chosen path's first
vertex to the entry vertex without changing any colors.

### Mixing and the rank bounds

Write `α=(N−1)/(d+l)`. The target expected count is `α` per
reflection, and `α` times the degree contribution `s_i∈{1,2}`
per rotation class. Mix rotation-block paths with probability
`λ` and reflection-block paths with probability `1−λ`, choosing
`λ(N−a)+(1−λ)(b−1)=αd`. Here `0<λ<1`: the bounds are equivalent
to `(N−b)d>(b−1)l` and `(N−a)l>(a−1)d`, which follow from
`N−b=b(h−1)`, `N−a=a(m−1)`, `l≤h/2`, and `d≤m−1`.

Put `β=λ/α` and `γ=(1−λ)/α`. The rotation and reflection
totals give `β≤d/(N−a)≤1/a` and `γ≤l/(N−b)≤1/b`. Subtract
the joins from the target. The residual **normalized** profile to
realize inside the reflection blocks is
```text
  (1 − β u_i) / (l − δ),   δ = β(a−1) < 1,
```
and inside the rotation blocks it is
```text
  (s_i − γ v_i) / (d − ε),   ε = γ(b−1) < 1.
```
These profiles are rational and nonnegative and each sums to one.

**Reflection ranks.** For a nonempty proper subset `A` of
reflection colors, write `p=|A|`, `c=l−p`. The subgroup these
reflections generate has order at least `2p`, so it suffices
that the residual mass of `Aᶜ` is at least `1/(2p)`.
If `c=1` the bound `βu_i≤δ/2` makes that mass at least
`(1−δ/2)/(p+1−δ)≥1/(2p)`, using `(p−1)(1−δ)≥0`.
For `c≥2` it is at least `(c−δ)/(p+c−δ)≥1/(2p)` since
`c−δ≥1` and `2p≥p+1`.

**Rotation ranks.** For a nonempty proper subset `A` of rotation
colors, write `p=Σ_{i∈A}s_i`, `c=d−p`. Its cyclic subgroup
has order at least `p+1`. If `c≥2`, the residual mass of
`Aᶜ` is at least `(c−ε)/(p+c−ε)≥1/(p+1)`, since
`c−ε≥1`. If `c=1` and the involution is not used as a join,
the residual mass is `1/(p+1−ε)≥1/(p+1)`.

The only remaining case is `c=1` and the involution is needed
as a join. Then the other rotation colors do not even generate the
quotient of coset indices, so they generate a proper subgroup of
`K`. Adding the involution generates `K`, hence the subgroup
has index two in `K`. Its needed complementary mass is only
`1/(m−1)`. We have `p+1≤m/2`, `b≥2`, `γ≤1/2`, and
`ε≥γ`. Thus
```text
  (m−1)(1−γ) + ε ≥ (m−1)(1−γ) + γ ≥ m/2 ≥ p+1.
```
This gives `(1−γ)/(p+1−ε)≥1/(m−1)` as required.

Both residual profiles are therefore realizable. The mixture has mean
count proportional to the orbit size of every generator class. Average
over left translations and clear rational denominators to obtain a
nonempty multiset with positive equal coverage of every edge.

[DihedralMix.lean](DihedralMix.lean) checks the existence and bounds
of the rational mixing coefficients and the three nontrivial
complementary rank inequalities, including the index-two case. Run
`lake env lean -DwarningAsError=true "$src/DihedralMix.lean"` in
the same project. The polytope and graph constructions above are
paper arguments.

This does not settle the conjecture for arbitrary vertex-transitive
graphs or the unrestricted Left to Solve step R1.H2.

## G9 — Non-Cayley generalized Petersen graphs up to order 4000

Let `GP(m,k)` have vertices `u_i, v_i` (`i ∈ Z_m`) and edges
`u_i u_{i+1}`, `v_i v_{i+k}` and spokes `u_i v_i`. It is
vertex-transitive and not Cayley exactly when `k² ≡ −1 (mod m)` or
`(m,k)=(10,2)`. For every such graph with `m < 2000` we give a fair
traversal: by the G1 census for `m ≤ 30`, and by the reduction
below with checked certificates for `31 ≤ m < 2000`. The odd case `m` is the open part.
Even `m` is also covered elsewhere (see [LITERATURE.md](LITERATURE.md)).

### Reduction to one spoke-rich Hamiltonian cycle

Let `k² ≡ −1`. The maps `ρ: u_i ↦ u_{i+1}, v_i ↦ v_{i+1}` and
`σ: u_i ↦ v_{ki}, v_i ↦ u_{ki}` are automorphisms. They are
vertex-transitive. For `m ≥ 31` the rim (`2m` edges) and the spokes
(`m` edges) are the edge orbits. By the [orbit-balance lemma](OrbitBalance.lean),
a weighted family of Hamiltonian paths averages to a fair traversal
when it uses spokes at rate `1/3` of its `2m−1` edges.

- `P₁ = u_1 u_2 … u_{m−1} u_0 v_0 v_k v_{2k} … v_{(m−1)k}` uses one
  spoke, since `k` is a unit mod `m`.
- Let a Hamiltonian cycle use `s ≥ (2m−1)/3` spokes. Delete one rim
  edge to get `P₂` with `s` spokes.

Take `P₁` with weight `α = 3s−(2m−1) ≥ 0` and `P₂` with weight
`β = 2m−4 > 0`. Then twice the spoke uses equals the rim uses,
`2(α+βs) = α(2m−2)+β(2m−1−s)` ([Lean](GPSpokes.lean)).

### Square switches

The 2-factor of the two rim cycles is a starting point. A square at `x`
is `{x, x+1, x+k, x+k+1}`. Switching it removes `u_x u_{x+1}`,
`u_{x+k} u_{x+k+1}`, `v_x v_{x+k}`, `v_{x+1} v_{x+k+1}` and adds the
four spokes at the square. Disjoint squares keep a 2-factor. For each
`31 ≤ m < 2000` and `k² ≡ −1`, `2 ≤ k < m/2`, the
[certificates](gp_certificates.jsonl) list `⌈(2m−1)/12⌉` disjoint
squares whose switch is one Hamiltonian cycle. It has
`4⌈(2m−1)/12⌉ ≥ (2m−1)/3` spokes.

[`check_gp.py`](check_gp.py) rebuilds each graph and the switched
edge set from scratch. It checks that `ρ` and `σ` are automorphisms
with exactly the two edge orbits, that the switched edges form one
Hamiltonian cycle, that `P₁` is a path, and the exact mixing
identity. [`search_gp.py`](search_gp.py) found the squares by random
packing and local exchange. For `m ≤ 30`, `GP(m,k)` has at most 60
vertices and is in the G1 cubic census.

This is a finite result. A uniform square pattern would prove all
odd `m`; see [GRAVEYARD.md](GRAVEYARD.md#arithmetic-progressions-of-squares-do-not-close-up).
