# Gillibert's fair traversal conjecture

Does every finite connected vertex-transitive graph with at least two
vertices admit a nonempty multiset of Hamiltonian paths in which each edge
occurs equally often? The conjecture implies the Hamiltonian-path form
of Lovász's conjecture.

[Original statement](https://github.com/Gillibert/ConjecturesGillibert/blob/main/fair_traversal_conjecture.tex) ·
[Left to Solve target](https://lefttosolve.com/p/gillibert-fair-traversal)

| File | Purpose |
| --- | --- |
| [LITERATURE.md](LITERATURE.md) | Known cases, reductions, and census sources |
| [ATTACKS.md](ATTACKS.md) | Attack lines and their scope |
| [RESULTS.md](RESULTS.md) | Exact census; all vertex-transitive graphs through order 31, Cayley graphs through order 47, and vertex-transitive graphs of orders 33–47 except 40; dihedral groups and Iwasawa groups; non-Cayley generalized Petersen graphs with `m < 2000` |
| [GRAVEYARD.md](GRAVEYARD.md) | Excluded shortcuts and scope limits |
| [LOG.md](LOG.md) | Research record |

[Census search](search_census.py) · [Dihedral search](search_dihedral.py) ·
[Exact dihedral search](search_dihedral_exact.py) ·
[Exact checker](check_census.py) ·
[Lean orbit-balance lemma](OrbitBalance.lean) ·
[Lean reflection-pair lemmas](ReflectionPairs.lean) ·
[Lean mixed-generator lemmas](MixedGenerators.lean) ·
[Lean graph-level prime-order theorem](DihedralTraversal.lean) ·
[Lean dihedral certificate checker](DihedralCertificates.lean) ·
[Lean mixing and rank inequalities](DihedralMix.lean) ·
[Generalized Petersen search](search_gp.py) ·
[Generalized Petersen checker](check_gp.py) ·
[Lean spoke mixing](GPSpokes.lean) ·
[Lean cyclic-coset blocks](CyclicCosetBlocks.lean) ·
[Cyclic-coset checks](check_cyclic_cosets.py) ·
[Small Cayley census](search_small_cayley.py) ·
[Lean profile convex hull](ProfileConvexHull.lean) ·
[Lean subgraph mixing](SubgraphMixing.lean) ·
[Unsplit Cayley census](search_irreducible_cayley.py) ·
[Minimal transitive census](search_vt_trans.py)
