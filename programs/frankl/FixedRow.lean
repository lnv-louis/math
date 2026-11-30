import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Basic

/-!
# The fixed-row pairing obstruction for Frankl's conjecture

Pairing rows by taking the union with a single fixed member would certify the half bound.
It need not work even in a separating family with no singleton or two-element member.
-/

namespace Frankl

theorem half_le_of_fixedRow {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hF : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) {i : α} {S : Finset α} (hS : S ∈ F)
    (hi : i ∈ S)
    (hinj : Set.InjOn (fun X => X ∪ S) (F.filter fun X => i ∉ X)) :
    F.card ≤ 2 * (F.filter fun X => i ∈ X).card := by
  have hle := Finset.card_le_card_of_injOn (t := F.filter fun X => i ∈ X)
    (fun X => X ∪ S) (by
      intro X hX
      rw [Finset.mem_coe, Finset.mem_filter] at hX ⊢
      exact ⟨hF X hX.1 S hS, Finset.mem_union_right X hi⟩) hinj
  have hsplit := F.card_filter_add_card_filter_not (fun X => i ∈ X)
  omega

/-- In a complement family of rows of size at most two, intersection with a row avoiding
`i` separates the rows containing `i` exactly when it retains every neighbor of `i`. -/
theorem inter_injective_iff {α : Type*} [DecidableEq α]
    (C : Finset (Finset α)) (hC : ∀ X ∈ C, X.card ≤ 2)
    (i : α) (hi : ({i} : Finset α) ∈ C) (T : Finset α) (hiT : i ∉ T) :
    Set.InjOn (fun X : Finset α => X ∩ T) {X | X ∈ C ∧ i ∈ X} ↔
      ∀ j ≠ i, ({i, j} : Finset α) ∈ C → j ∈ T := by
  constructor
  · intro hinj j hji hij
    by_contra hjT
    have heq : ({i, j} : Finset α) ∩ T = {i} ∩ T := by
      ext k
      by_cases hk : k ∈ T
      · have hki : k ≠ i := fun e => hiT (e ▸ hk)
        have hkj : k ≠ j := fun e => hjT (e ▸ hk)
        simp [hki, hkj]
      · simp [hk]
    have hrows := hinj (x₁ := ({i, j} : Finset α)) (x₂ := ({i} : Finset α))
      ⟨hij, by simp⟩ ⟨hi, by simp⟩ heq
    have hj : j ∈ ({i} : Finset α) := hrows ▸ (by simp : j ∈ ({i, j} : Finset α))
    exact hji (Finset.mem_singleton.mp hj)
  · intro hT X hX Y hY heq
    change X ∩ T = Y ∩ T at heq
    have retain (Z : Finset α) (hZ : Z ∈ C ∧ i ∈ Z) {j : α}
        (hji : j ≠ i) (hj : j ∈ Z) : j ∈ T := by
      have hsub : ({i, j} : Finset α) ⊆ Z := by
        simp [Finset.insert_subset_iff, hZ.2, hj]
      have hrow := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hji.symm]
        exact hC Z hZ.1)
      exact hT j hji (hrow.symm ▸ hZ.1)
    ext j
    by_cases hji : j = i
    · subst j
      simp [hX.2, hY.2]
    · constructor
      · intro hj
        have hmem := Finset.mem_inter.mpr ⟨hj, retain X hX hji hj⟩
        rw [heq] at hmem
        exact (Finset.mem_inter.mp hmem).1
      · intro hj
        have hmem := Finset.mem_inter.mpr ⟨hj, retain Y hY hji hj⟩
        rw [← heq] at hmem
        exact (Finset.mem_inter.mp hmem).1

def obstruction : Finset (Finset (Fin 5)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}, {0, 2, 4}, {0, 1, 2, 4}, {1, 3, 4},
   {0, 1, 3, 4}, {2, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}, {0, 1, 2, 3, 4}}

theorem obstruction_properties :
    (∀ X ∈ obstruction, ∀ Y ∈ obstruction, X ∪ Y ∈ obstruction) ∧
    (∀ X ∈ obstruction, 3 ≤ X.card) ∧
    (∃ X ∈ obstruction, X.card = 3) ∧
    obstruction.card = 11 ∧
    (∀ i j : Fin 5, i ≠ j →
      (obstruction.filter fun X => i ∈ X) ≠ (obstruction.filter fun X => j ∈ X)) ∧
    (∀ i : Fin 5, (obstruction.filter fun X => i ∈ X).card = 8) ∧
    (∀ i j : Fin 5, i ≠ j →
      ∃ X ∈ obstruction, X.map (Equiv.swap i j).toEmbedding ∉ obstruction) := by
  decide

theorem obstruction_collision :
    ∀ i : Fin 5, ∀ S ∈ obstruction, i ∈ S →
      ∃ X ∈ obstruction, ∃ Y ∈ obstruction,
        i ∉ X ∧ i ∉ Y ∧ X ≠ Y ∧ X ∪ S = Y ∪ S := by
  decide

#print axioms half_le_of_fixedRow
#print axioms inter_injective_iff
#print axioms obstruction_properties
#print axioms obstruction_collision

end Frankl
