module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Copy

public section

/-!
# Ramsey numbers of `C₄` versus stars

For graphs `H₁`, `H₂`, the Ramsey number `R(H₁, H₂)` is the least `N` such that every
graph `G` on `N` vertices contains `H₁`, or its complement `Gᶜ` contains `H₂`.
Here `H₁ = C₄ = cycleGraph 4` and `H₂ = K_{1,n} = completeBipartiteGraph Unit (Fin n)`,
the star with `n` leaves. "Contains" is Mathlib's `IsContained`: there is an injective
graph homomorphism (a copy, not necessarily induced).

* `Erdos552.ramsey_C4_star_upper_of_even`: for even `m ≥ 4`,
  `R(C₄, K_{1,m²+2}) ≤ m² + m + 3`. This is a special case of L. Boza,
  arXiv:2409.12770v1, Theorem 5.
* `Erdos552.ramsey_C4_star_102`: `R(C₄, K_{1,102}) = 113`. The upper bound is the case
  `m = 10` above (Boza's Proposition 12). The lower bound is a `C₄`-free 10-regular
  graph on 112 vertices.

Context: Erdős Problem #552 (Burr, Erdős, Faudree, Rousseau and Schelp, 1989) asks for
`R(C₄, K_{1,n})`; the general bounds are `n + √n - 6 n^{11/40} ≤ R(C₄, K_{1,n}) ≤
n + ⌈√n⌉ + 1`. These theorems give exact values only. They prove no case of the open
second question of #552.
-/

open SimpleGraph

/-- For even `m ≥ 4`, every graph on `m² + m + 3` vertices contains `C₄`, or its
complement contains the star `K_{1,m²+2}`. That is, `R(C₄, K_{1,m²+2}) ≤ m² + m + 3`. -/
theorem Erdos552.ramsey_C4_star_upper_of_even (m : ℕ) (hm : 4 ≤ m) (heven : Even m)
    (G : SimpleGraph (Fin (m ^ 2 + m + 3))) :
    (cycleGraph 4).IsContained G ∨
      (completeBipartiteGraph Unit (Fin (m ^ 2 + 2))).IsContained Gᶜ := by
  sorry

/-- `R(C₄, K_{1,102}) = 113`: every graph on 113 vertices contains `C₄` or has the star
`K_{1,102}` in its complement, and some graph on 112 vertices does neither. -/
theorem Erdos552.ramsey_C4_star_102 :
    (∀ G : SimpleGraph (Fin 113),
      (cycleGraph 4).IsContained G ∨ (completeBipartiteGraph Unit (Fin 102)).IsContained Gᶜ) ∧
    (∃ G : SimpleGraph (Fin 112),
      ¬ (cycleGraph 4).IsContained G ∧
        ¬ (completeBipartiteGraph Unit (Fin 102)).IsContained Gᶜ) := by
  sorry
