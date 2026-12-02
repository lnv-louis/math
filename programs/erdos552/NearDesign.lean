import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace Erdos552

theorem two_step_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (uniqueCommon : ∀ ⦃a b x y : V⦄, a ≠ b → x ≠ y →
      G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → False)
    (v : V) :
    ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ Fintype.card V - 1 := by
  let B (u : V) := (G.neighborFinset u).erase v
  have disj : (G.neighborFinset v : Set V).PairwiseDisjoint B := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hax : x ≠ v ∧ G.Adj a x := by simpa [B] using hx
    have hbx : x ≠ v ∧ G.Adj b x := by simpa [B] using hy
    have hva : G.Adj v a := by simpa using ha
    have hvb : G.Adj v b := by simpa using hb
    exact uniqueCommon hab hax.1.symm hva.symm hvb.symm hax.2 hbx.2
  have subset : (G.neighborFinset v).biUnion B ⊆ Finset.univ.erase v := by
    intro x hx
    obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hx
    simp only [B, Finset.mem_erase] at hxu
    simp [hxu.1]
  have sizes : ∑ u ∈ G.neighborFinset v, (G.degree u - 1) =
      ∑ u ∈ G.neighborFinset v, (B u).card := by
    apply Finset.sum_congr rfl
    intro u hu
    have hvu : G.Adj v u := by simpa using hu
    have hmem : v ∈ G.neighborFinset u := by simpa using hvu.symm
    simp [B, Finset.card_erase_of_mem hmem]
  rw [sizes, ← Finset.card_biUnion disj]
  simpa using Finset.card_le_card subset

theorem two_step_excess_bound {q k t : ℤ}
    (h : t * (q - k - 1) ≤ q * (q + 1))
    (hq : (k + 1) * (k + 2) < q - k - 1) :
    t ≤ q + k + 2 := by
  by_contra! ht
  have hmul : (q + k + 3) * (q - k - 1) ≤ t * (q - k - 1) := by
    have hpos : 0 < q - k - 1 := by
      have hprod : 0 ≤ (k + 1) * (k + 2) := by
        by_cases hk : -1 ≤ k
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      omega
    exact mul_le_mul_of_nonneg_right (by omega) hpos.le
  linarith [show (q + k + 3) * (q - k - 1) =
    q * (q + 1) + (q - k - 1) - (k + 1) * (k + 2) by ring]

end Erdos552
