import Mathlib

/-!
# Coset strides and profile bounds for generalized dicyclic groups

The outside-block stride, outside complementary rank inequality, and
involution join bound in G15.
-/

namespace Gillibert

open scoped Pointwise

/-- Conjugation to the stride or its inverse suffices for the cyclic coset step. -/
theorem dicyclic_stride_factor {G : Type*} [Group G] (H : Subgroup G) (p s : G)
    (hp : p ∈ H) (hconj : ∀ g ∈ H, g * (p * s) * g⁻¹ = p * s ∨
      g * (p * s) * g⁻¹ = (p * s)⁻¹) :
    (Subgroup.zpowers (p * s) : Set G) * H = (↑(H ⊔ Subgroup.zpowers s) : Set G) := by
  have hn : H ≤ Subgroup.normalizer (Subgroup.zpowers (p * s) : Set G) := by
    intro g hg
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
    change Subgroup.zpowers (g * (p * s) * g⁻¹) = Subgroup.zpowers (p * s)
    rcases hconj g hg with h | h
    · rw [h]
    · rw [h, Subgroup.zpowers_inv]
  have hsup : H ⊔ Subgroup.zpowers (p * s) = H ⊔ Subgroup.zpowers s := by
    apply le_antisymm
    · apply sup_le le_sup_left
      rw [Subgroup.zpowers_le]
      exact (H ⊔ Subgroup.zpowers s).mul_mem
        ((show H ≤ H ⊔ Subgroup.zpowers s from le_sup_left) hp)
        ((show Subgroup.zpowers s ≤ H ⊔ Subgroup.zpowers s from le_sup_right)
          (Subgroup.mem_zpowers s))
    · apply sup_le le_sup_left
      rw [Subgroup.zpowers_le]
      simpa only [inv_mul_cancel_left] using
        (H ⊔ Subgroup.zpowers (p * s)).mul_mem
          ((show H ≤ H ⊔ Subgroup.zpowers (p * s) from le_sup_left) (H.inv_mem hp))
          ((show Subgroup.zpowers (p * s) ≤ H ⊔ Subgroup.zpowers (p * s) from le_sup_right)
            (Subgroup.mem_zpowers (p * s)))
  rw [← Subgroup.coe_mul_of_right_le_normalizer_left _ _ hn, sup_comm, hsup]

theorem dicyclic_outside_rank (p c δ : ℚ) (hp : 1 ≤ p) (hc : 1 ≤ c)
    (hδ : δ ≤ 1 / 2) :
    1 / (4 * p) ≤ (c - δ) / (p + c - δ) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_nonneg (show 0 ≤ 4 * p - 1 by linarith)
    (show 0 ≤ c - δ - 1 / 2 by linarith)]

/-- A join color that never occurs consecutively takes at most half the vertices. -/
theorem twice_count_marked_joins_le (l : List Bool)
    (h : l.IsChain fun a b => a = true → b = false) :
    2 * l.count true ≤ l.length + 1 := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton x => cases x <;> decide
  | cons_cons x y xs ih ih' =>
    obtain ⟨hxy, hy⟩ := List.isChain_cons_cons.mp h
    cases x with
    | false =>
      have ht := ih' y hy
      simp only [List.length_cons] at ht
      simp only [List.count_cons_of_ne Bool.false_ne_true, List.length_cons]
      omega
    | true =>
      have he : y = false := hxy rfl
      subst y
      have ht := ih (List.IsChain.tail hy)
      simp only [List.count_cons_self, List.count_cons_of_ne Bool.false_ne_true, List.length_cons]
      omega

#print axioms dicyclic_stride_factor
#print axioms dicyclic_outside_rank
#print axioms twice_count_marked_joins_le

end Gillibert
