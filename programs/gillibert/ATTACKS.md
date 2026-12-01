# Attack lines

| ID | Status | Statement or test |
| --- | --- | --- |
| G1 | [Finite result](RESULTS.md#g1--exact-census-certificates) | Search Hamiltonian paths by edge-orbit count vector, prioritizing cubic graphs as a source of non-edge-transitive cases. Recover integer path multiplicities and check them independently. |
| G2 | Criterion | A disproof requires an integer orbit weight whose maximum path weight is below the uniform-edge target. Prove the maximum by exhaustive search or a checked upper-bound certificate; an infeasible LP on sampled paths does not suffice. |
| G3 | [Subclass proof](RESULTS.md#g3--reflection-generated-dihedral-cayley-graphs) | Pair reflection matchings with unit differences and delete each edge from the resulting Hamiltonian cycles. Covers all connected reflection-only Cayley graphs of dihedral order twice a prime. |
| G4 | [Subclass proof](RESULTS.md#g4--mixed-dihedral-generators-with-unit-rotations) | Mix row paths with zigzags or G3 paths. Covers mixed dihedral generating sets at prime rotation orders and some composite orders. |
| G5 | [Subclass proof](RESULTS.md#g5--dihedral-coset-prefix-paths) | Visit subgroup cosets in blocks for each ordering of the generators. Covers odd rotation order, reflection-only graphs, and graphs with just one reflection. |
| G6 | [Subclass proof](RESULTS.md#g6--mixing-whole-rotation-and-reflection-subgraphs) | Mix fair circulant paths with fair paths in reflection components. Covers all mixed unit-rotation sets and some nonunit-rotation sets. |
| G7 | [Finite result](RESULTS.md#g7--small-composite-orders) | Enumerate connected generating sets up to dihedral automorphisms and certify all rotation-order-twelve cases outside the paper criteria by exact profile search. |
| G8 | [Dihedral proof](RESULTS.md#g8--all-connected-dihedral-cayley-graphs) | Mix two coset partitions; rank inequalities absorb the quotient joins into the desired internal profiles. |
| G9 | [Finite result](RESULTS.md#g9--non-cayley-generalized-petersen-graphs-up-to-order-4000) | Reduce non-Cayley `GP(m,k)` to one Hamiltonian cycle with a third of its edges on spokes; certify such cycles by square switches for `m < 2000`. |
| G10 | [Subclass proof](RESULTS.md#g10--cyclic-coset-factors-from-circulants-to-nonabelian-groups) | Replace quotients by cyclic left-coset transversals to obtain the directed profile polytope for groups with permutable subgroups, including all abelian groups. |
| G11 | [Subclass proof and census](RESULTS.md#g11--the-cyclic-boundary-and-fair-traversal-on-a4) | Characterize when G10 is automatic, mix spanning subgraph families on `A₄`, and certify the remaining Cayley cases through order 21. |
| G12 | [Finite result and Lean reduction](RESULTS.md#g12--splitting-generating-sets-cayley-graphs-through-order-32-and-all-vertex-transitive-graphs-through-order-31) | Reduce Cayley graphs to generating sets that do not split into two generating sets, mix subgraph families in Lean, and certify Cayley graphs through order 32 and orbital graphs of minimal transitive groups through order 30. |
| G13 | [Finite result](RESULTS.md#g13--cayley-graphs-through-order-47-and-vertex-transitive-graphs-of-orders-3347-except-40) | Extend the G12 census to Cayley graphs through order 47 and to orbital graphs of minimal transitive groups of degrees 33–46 except 40, with cheap transitive-subgroup filters and thinned-subgraph path sampling. |
| G16 | [Product closure and lifting obstruction](NILPOTENT.md) | Mix two Cartesian block families; a central quotient of the order-27 Heisenberg group has only zero-voltage Hamiltonian cycles. |
| G17 | [Prime-cube proof](HEISENBERG.md) | Splice the separate Heisenberg cycle lifts and mix paths with abelian plane blocks after reducing by deletion covers. |
| G18 | [Prime-four subclass](PRIME_FOURTH.md) | Lift Heisenberg two-color paths through an index-`p` subgroup and mix the resulting three-color profiles. |
