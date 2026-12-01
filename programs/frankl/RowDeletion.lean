import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Nonworsening row deletion in truncated cubes

An absent row has a point avoided by all retained subrows. In a truncated
cube, this forces a subcube of rows to be absent. Counting incidences gives
a large absent row whenever deletion does not increase any frequency.
-/

namespace Frankl.RowDeletion

open Finset

variable {α : Type*} [DecidableEq α]

def UnionClosed (G : Finset (Finset α)) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G

def count (G : Finset (Finset α)) (i : α) : ℕ :=
  (G.filter fun A => i ∈ A).card

def truncatedCube (U : Finset α) : Finset (Finset α) :=
  U.powerset.filter fun A => A = ∅ ∨ 3 ≤ A.card

private theorem biUnion_mem {G H : Finset (Finset α)} (hG : UnionClosed G)
    (hHG : H ⊆ G) (hH : H.Nonempty) : H.biUnion id ∈ G := by
  induction H using Finset.induction_on with
  | empty => simp at hH
  | @insert A H hA ih =>
    rw [Finset.biUnion_insert]
    have hAG := hHG (Finset.mem_insert_self A H)
    by_cases h : H.Nonempty
    · exact hG A hAG _ (ih (Finset.Subset.trans (Finset.subset_insert A H) hHG) h)
    · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hAG

/-- A nonempty absent row has a point in none of its retained subrows. -/
theorem exists_avoided_point {G : Finset (Finset α)} (hG : UnionClosed G)
    {A : Finset α} (hA : A.Nonempty) (hAG : A ∉ G) :
    ∃ i ∈ A, ∀ B ∈ G, B ⊆ A → i ∉ B := by
  let H := G.filter fun B => B ⊆ A
  have hsub : H.biUnion id ⊆ A := by
    intro i hi
    obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp hB).2 hiB
  have hnsub : ¬ A ⊆ H.biUnion id := by
    intro h
    obtain ⟨i, hi⟩ := hA
    obtain ⟨B, hB, _⟩ := Finset.mem_biUnion.mp (h hi)
    exact hAG (Finset.Subset.antisymm h hsub ▸ biUnion_mem hG (Finset.filter_subset _ _) ⟨B, hB⟩)
  obtain ⟨i, hi, hiH⟩ := Finset.not_subset.mp hnsub
  exact ⟨i, hi, fun B hB hBA hiB => hiH (Finset.mem_biUnion.mpr
    ⟨B, Finset.mem_filter.mpr ⟨hB, hBA⟩, hiB⟩)⟩

private theorem card_deleted_of_large_row {U A : Finset α} {G : Finset (Finset α)}
    (hG : UnionClosed G) (hAU : A ⊆ U) (hA : 3 ≤ A.card) (hAG : A ∉ G) :
    2 ^ (A.card - 3) ≤ (truncatedCube U \ G).card := by
  obtain ⟨i, hi, hmiss⟩ := exists_avoided_point hG (Finset.card_pos.mp (by omega)) hAG
  have htwo : 2 ≤ (A.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨S, hS, hSCard⟩ := Finset.exists_subset_card_eq htwo
  have hiS : i ∉ S := fun h => Finset.notMem_erase i A (hS h)
  let T := insert i S
  have hT : T ⊆ A := Finset.insert_subset hi (hS.trans (Finset.erase_subset _ _))
  have hTCard : T.card = 3 := by rw [Finset.card_insert_of_notMem hiS, hSCard]
  let P := (A \ T).powerset
  have himage : P.image (T ∪ ·) ⊆ truncatedCube U \ G := by
    intro C hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    have hB' := Finset.mem_powerset.mp hB
    have hunion : T ∪ B ⊆ A := Finset.union_subset hT (hB'.trans Finset.sdiff_subset)
    have hiT : i ∈ T ∪ B := Finset.mem_union_left B (Finset.mem_insert_self i S)
    have hcard := Finset.card_le_card (Finset.subset_union_left (s₁ := T) (s₂ := B))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hunion.trans hAU), Or.inr (hTCard ▸ hcard)⟩,
      fun h => hmiss _ h hunion hiT⟩
  have hinj : Set.InjOn (T ∪ ·) (↑P : Set (Finset α)) := by
    intro B hB C hC heq
    have hb := Finset.mem_powerset.mp (Finset.mem_coe.mp hB)
    have hc := Finset.mem_powerset.mp (Finset.mem_coe.mp hC)
    have cancel {D : Finset α} (hd : D ⊆ A \ T) : (T ∪ D) \ T = D := by
      ext x
      have hnot : x ∈ D → x ∉ T := fun hx => (Finset.mem_sdiff.mp (hd hx)).2
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    simpa only [cancel hb, cancel hc] using congrArg (· \ T) heq
  have h := Finset.card_le_card himage
  rwa [Finset.card_image_of_injOn hinj, Finset.card_powerset,
    Finset.card_sdiff_of_subset hT, hTCard] at h

/-- If a truncated cube is strictly above half at each point, deleting rows
without increasing any frequency requires exponentially many deletions. -/
theorem exponential_deletion {U : Finset α} (hU : U.Nonempty) {G : Finset (Finset α)}
    (hG : UnionClosed G) (hsub : G ⊆ truncatedCube U) (hne : G ≠ truncatedCube U)
    (habove : ∀ i ∈ U, (truncatedCube U).card < 2 * count (truncatedCube U) i)
    (hnoIncrease : ∀ i ∈ U, count G i * (truncatedCube U).card ≤
      count (truncatedCube U) i * G.card) :
    2 ^ (U.card / 2 - 2) ≤ (truncatedCube U \ G).card := by
  let F := truncatedCube U
  let D := F \ G
  have hD : 0 < D.card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr
    (fun h => hne (Finset.Subset.antisymm hsub h)))
  have hcard : D.card + G.card = F.card := Finset.card_sdiff_add_card_eq_card hsub
  have hcount (i : α) : count D i + count G i = count F i := by
    have hfilter : (D.filter fun A => i ∈ A) =
        (F.filter fun A => i ∈ A) \ (G.filter fun A => i ∈ A) := by
      ext A
      simp only [D, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    simp only [count, hfilter]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hsub)
  have hhalf (i : α) (hi : i ∈ U) : D.card < 2 * count D i := by
    have hbalance : count F i * D.card ≤ count D i * F.card := by
      have h := hnoIncrease i hi
      change count G i * F.card ≤ count F i * G.card at h
      nlinarith only [h, congrArg (fun n => count F i * n) hcard,
        congrArg (fun n => n * F.card) (hcount i)]
    have hmul := Nat.mul_lt_mul_of_pos_right (habove i hi) hD
    change F.card * D.card < (2 * count F i) * D.card at hmul
    by_contra! h
    nlinarith only [hmul, hbalance, Nat.mul_le_mul_left F.card h]
  have hlarge : ∃ A ∈ D, U.card < 2 * A.card := by
    by_contra! h
    have hl := Finset.sum_lt_sum_of_nonempty hU (fun i hi => hhalf i hi)
    have hr := Finset.sum_le_sum (s := D) (fun A hA => h A hA)
    have heq : (∑ i ∈ U, count D i) = ∑ A ∈ D, A.card := by
      rw [show (∑ i ∈ U, count D i) = ∑ i ∈ U, (D.bipartiteAbove (· ∈ ·) i).card from rfl,
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
      apply Finset.sum_congr rfl
      intro A hA
      have hAU := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hA).1).1
      exact congrArg Finset.card (Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hAU))
    rw [← Finset.mul_sum, heq, Finset.sum_const, nsmul_eq_mul] at hl
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hr
    exact (not_lt_of_ge hr) (by simpa [Nat.mul_comm] using hl)
  obtain ⟨A, hA, hlarge⟩ := hlarge
  obtain ⟨hAU, he⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hA).1
  have h3 : 3 ≤ A.card := by
    rcases he with h0 | h3
    · simp [h0] at hlarge
    · exact h3
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans
    (card_deleted_of_large_row hG (Finset.mem_powerset.mp hAU) h3 (Finset.mem_sdiff.mp hA).2)

#print axioms exists_avoided_point
#print axioms exponential_deletion

end Frankl.RowDeletion
