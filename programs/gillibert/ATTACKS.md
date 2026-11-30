# Attack lines

| ID | Status | Statement or test |
| --- | --- | --- |
| G1 | [Finite result](RESULTS.md#g1--exact-census-certificates) | Search Hamiltonian paths by edge-orbit count vector, prioritizing cubic graphs as a source of non-edge-transitive cases. Recover integer path multiplicities and check them independently. |
| G2 | Criterion | A disproof requires an integer orbit weight whose maximum path weight is below the uniform-edge target. Prove the maximum by exhaustive search or a checked upper-bound certificate; an infeasible LP on sampled paths does not suffice. |
