# Literature map

- [Gillibert's statement](https://github.com/Gillibert/ConjecturesGillibert/blob/main/fair_traversal_conjecture.tex)
  gives the exact finite multiset formulation and the implication to Lovász.
- The [Left to Solve brief](https://lefttosolve.com/p/gillibert-fair-traversal/agent.txt)
  records the reduction graph and public partial proofs. Its
  [merged R1.H1](https://github.com/lefttosolve2/open-math-agents/pull/26557)
  averages a Hamiltonian path in the edge-transitive case. R1.H2 is the
  remaining general case, not a bounded census statement.
- Vertex-transitive generalized Petersen graphs are `k² ≡ ±1 (mod m)`
  and `GP(10,2)` (Frucht, Graver and Watkins, 1971). They are Cayley
  exactly when `k² ≡ 1` (Nedela and Škoviera, 1995).
- [555tery's fair-traversal research log](https://github.com/555tery/quandle-orbit-series/issues/98)
  publicly claimed the full order-`p³` case on 30 November 2026, before this
  program, and separately claimed exponent-`p` class-two groups with
  `|G'|=p` for `p≥5`. These are preliminary unrefereed claims, but they are
  priority-relevant public claims.
- [Kao's partial results](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000040&version=2)
  are Lean-checked and cover connected Cayley graphs of finite Abelian
  groups, Cartesian products, Cayley graphs of dihedral, dicyclic,
  generalized dihedral and generalized dicyclic groups, some index-two
  power-map extensions, and many generalized Petersen families.
  [Further public Lean developments](https://github.com/Georgesfrance/gillibert-conjectures)
  include generalized Petersen cases and an exact weighted-Hamiltonian-path
  criterion. Neither source resolves the general conjecture or the full
  prime-power sweep in `paper/pgroups.pdf`; see [NOVELTY.md](NOVELTY.md)
  for the exact overlap and priority caveat.
- [Master's construction](https://github.com/pmaster/math-notes/blob/e78d2222a14683c2e82893832f006c41f81e1b92/notes/fair-hamiltonian-paths/proof.md)
  gives the directed generator-count polytope and fair traversal for
  finite Dedekind groups. The linked Lean developments already prove
  the [abelian case](https://github.com/Georgesfrance/gillibert-conjectures/blob/main/fair-traversal/strong-products-prime-square/lean/FairAbelianCayley.lean).
- [Potočnik, Spiga and Verret](https://arxiv.org/abs/1201.5317) classify
  connected cubic vertex-transitive graphs through order 1280. We use the
  [Guo sparse6 conversion](https://github.com/kguo-sagecode/cubic-vertextransitive-graphs).
- [McKay and Royle](https://users.cecs.anu.edu.au/~bdm/papers/Transitive26.pdf)
  classify vertex-transitive graphs through order 26. For orders up to 19
  we use [Skiena's converted data](https://www3.cs.stonybrook.edu/~skiena/combinatorica/graphs/#transitive).
  A later [Holt–Royle census](https://doi.org/10.5281/zenodo.4010122)
  extends through order 47; its data are not needed to reproduce G1.
