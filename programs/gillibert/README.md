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
| [RESULTS.md](RESULTS.md) | Exact census of connected vertex-transitive graphs through order 47; dihedral, Iwasawa, and generalized dicyclic groups; non-Cayley generalized Petersen graphs with `m < 2000` |
| [NILPOTENT.md](NILPOTENT.md) | Cartesian product closure and an order-27 obstruction to lifting quotient cycles |
| [HEISENBERG.md](HEISENBERG.md) | Fair traversal for all connected Cayley graphs on groups of order `p³` |
| [PRIME_FOURTH.md](PRIME_FOURTH.md) | Three-color fair traversal on `H_p × C_p` and the limit of G17's abelian-block step |
| [PRIME_FOURTH_CLASS_TWO.md](PRIME_FOURTH_CLASS_TWO.md) | Fair traversal for all prime-fourth groups of nilpotency class at most two, settling the G18 order-81 obstruction |
| [PRIME_FOURTH_MAXIMAL.md](PRIME_FOURTH_MAXIMAL.md) | Fair traversal for all maximal-class prime-fourth groups |
| [CLASS_TWO.md](CLASS_TWO.md) | Fair traversal in class two at order `p⁵`, and at arbitrary odd prime-power order with cyclic commutator subgroup |
| [PRIME_SIXTH_CLASS_TWO.md](PRIME_SIXTH_CLASS_TWO.md) | Rank-two drift lifts (G25): fair traversal in class two for every odd prime-power group of order `p⁶` or `p⁷` and arbitrary order with `\|G'\| ≤ p²` |
| [ORDER64.md](ORDER64.md) | Fair traversal on all 267 groups of order 64, by deletion mixing, checked coset sweeps and path certificates |
| [PRIME_SIXTH_HIGHER_CLASS.md](PRIME_SIXTH_HIGHER_CLASS.md) | Higher-class order `p⁶`: all index-`p²` lifts, a unitriangular index-`p⁴` lift, and portable order-729 certificates covering every exported row for all 360 higher-class groups, conditional on the G27 rules |
| [PRIME_FIFTH_HIGHER_CLASS.md](PRIME_FIFTH_HIGHER_CLASS.md) | Higher-class order `p⁵`: all groups at `p=2,3`, general index lifts, and two class-three families |
| [PRIME_FIFTH_INDEX_CUBE.md](PRIME_FIFTH_INDEX_CUBE.md), [PRIME_FIFTH_RANK_TWO.md](PRIME_FIFTH_RANK_TWO.md) | Remaining index-`p³` lifts at order `p⁵` (G23, G24) |
| [paper/pgroups.pdf](paper/pgroups.pdf) ([source](paper/pgroups.tex)) | Self-contained draft of G17–G24: every Cayley graph of order `p³`, `p⁴`, `p⁵` is fair, with audit and exact verification scope |
| [NOVELTY.md](NOVELTY.md) | Priority audit: what overlaps Kao and other public partial results, and what appears new |
| [LEAN_VERIFICATION.md](LEAN_VERIFICATION.md) | Exact Lean verification scope: what is kernel-checked and what is not |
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
[Lean Cartesian mixing and cycle-voltage check](NilpotentTraversal.lean) ·
[Lean Heisenberg path and mixing bounds](HeisenbergTraversal.lean) —
component-level checks, not a full formal proof of the graph-level `p³` theorem ·
[Unsplit Cayley census](search_irreducible_cayley.py) ·
[Minimal transitive census](search_vt_trans.py) ·
[Lean class-two rank-two drift lifts](PrimeSixthClassTwo.lean) ·
[Order-729 portable records](order729_portable.jsonl.gz) ·
[Order-729 replay checker](order729_portable_check.py) ·
[Order-729 independent checker](order729_independent_check.py) ·
[Order-729 row completeness](order729_completeness.py) ·
[Order-729 periodic search](order729_periodic_search.py)
