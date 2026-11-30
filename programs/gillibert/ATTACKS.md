# Attack lines

| ID | Status | Statement or test |
| --- | --- | --- |
| G1 | [Finite result](RESULTS.md#g1--exact-census-certificates) | Search Hamiltonian paths by edge-orbit count vector, prioritizing cubic graphs as a source of non-edge-transitive cases. Recover integer path multiplicities and check them independently. |
| G2 | Criterion | A disproof requires an integer orbit weight whose maximum path weight is below the uniform-edge target. Prove the maximum by exhaustive search or a checked upper-bound certificate; an infeasible LP on sampled paths does not suffice. |
| G3 | [Subclass proof](RESULTS.md#g3--reflection-generated-dihedral-cayley-graphs) | Pair reflection matchings with unit differences and delete each edge from the resulting Hamiltonian cycles. Covers all connected reflection-only Cayley graphs of dihedral order twice a prime. |
| G4 | [Subclass proof](RESULTS.md#g4--mixed-dihedral-generators-with-unit-rotations) | Mix row paths with zigzags or G3 paths. Covers mixed dihedral generating sets at prime rotation orders and some composite orders. |
