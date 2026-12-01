import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Small rows in half-frequency families

Let `F` be union-closed with every point at most half. If a row `p ∈ F`
has at least as many rows disjoint from it as rows containing it, the
injection `X ↦ X ∪ p` is onto the rows containing `p`. This holds for
`p = {a}` and for `p = {a, b}`. A singleton row splits `F` as a family on
one fewer point times `{∅, {a}}`, so the census can exclude singletons.
-/

namespace Frankl.SmallRows

open Finset

variable {α : Type*} [DecidableEq α]

def UnionClosed (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def count (F : Finset (Finset α)) (i : α) : ℕ :=
  (F.filter fun A => i ∈ A).card

/-- If at least as many rows avoid `p` as contain it, removing `p` from a
row containing it gives a row. -/
theorem sdiff_mem {F : Finset (Finset α)} (hF : UnionClosed F) {p : Finset α}
    (hp : p ∈ F)
    (hcard : (F.filter fun X => p ⊆ X).card ≤ (F.filter fun X => Disjoint p X).card)
    {Y : Finset α} (hY : Y ∈ F) (hpY : p ⊆ Y) : Y \ p ∈ F := by
  by_contra hYp
  have hsub : (F.filter fun X => Disjoint p X).image (· ∪ p) ⊆
      (F.filter fun X => p ⊆ X).erase Y := by
    intro Z hZ
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hZ
    rw [mem_filter] at hX
    refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hF X hX.1 p hp, subset_union_right⟩⟩
    rintro rfl
    apply hYp
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint hX.2.symm]
    exact hX.1
  have hinj : Set.InjOn (· ∪ p) (F.filter fun X => Disjoint p X : Set (Finset α)) := by
    intro X hX X' hX' h
    simp only [coe_filter, Set.mem_ofPred_eq] at hX hX'
    have h' : (X ∪ p) \ p = (X' ∪ p) \ p := by simp only at h; rw [h]
    rwa [union_sdiff_right, union_sdiff_right, sdiff_eq_self_of_disjoint hX.2.symm,
      sdiff_eq_self_of_disjoint hX'.2.symm] at h'
  have h1 := (card_le_card hsub).trans_lt (card_erase_lt_of_mem (mem_filter.mpr ⟨hY, hpY⟩))
  rw [card_image_of_injOn hinj] at h1
  omega

theorem card_filter_split (F : Finset (Finset α)) (a : α) :
    count F a + (F.filter fun X => a ∉ X).card = F.card := by
  unfold count
  exact card_filter_add_card_filter_not _

/-- A singleton row with its point at most half: erasing the point keeps
every row in the family. -/
theorem erase_mem_of_singleton {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : 2 * count F a ≤ F.card) {Y : Finset α} (hY : Y ∈ F)
    (haY : a ∈ Y) : Y.erase a ∈ F := by
  have hsplit := card_filter_split F a
  have hc : (F.filter fun X => ({a} : Finset α) ⊆ X).card ≤
      (F.filter fun X => Disjoint ({a} : Finset α) X).card := by
    simp only [singleton_subset_iff, disjoint_singleton_left]
    unfold count at hsplit hhalf
    omega
  have h := sdiff_mem hF ha hc hY (singleton_subset_iff.mpr haY)
  rwa [sdiff_singleton_eq_erase] at h

/-- With a singleton row `{a}` at most half, the rows containing `a` and
the rows avoiding it correspond through `insert a` and `erase a`. -/
theorem card_filter_mem_eq {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : 2 * count F a ≤ F.card) (q : Finset α → Prop) [DecidablePred q]
    (hq : ∀ X, q (insert a X) ↔ q X) :
    (F.filter fun X => a ∈ X ∧ q X).card = (F.filter fun X => a ∉ X ∧ q X).card := by
  refine card_bij' (fun X _ => X.erase a) (fun X _ => insert a X) ?_ ?_ ?_ ?_
  · intro X hX
    simp only [mem_filter] at hX ⊢
    refine ⟨erase_mem_of_singleton hF ha hhalf hX.1 hX.2.1, notMem_erase a X, ?_⟩
    rw [← hq, insert_erase hX.2.1]
    exact hX.2.2
  · intro X hX
    simp only [mem_filter] at hX ⊢
    refine ⟨?_, mem_insert_self a X, (hq X).mpr hX.2.2⟩
    rw [insert_eq, union_comm]
    exact hF X hX.1 {a} ha
  · intro X hX
    exact insert_erase (mem_filter.mp hX).2.1
  · intro X hX
    exact erase_insert (mem_filter.mp hX).2.1

/-- The family of rows avoiding `a` has half the rows. -/
theorem card_eq_two_mul {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : 2 * count F a ≤ F.card) :
    F.card = 2 * (F.filter fun X => a ∉ X).card := by
  have h := card_filter_mem_eq hF ha hhalf (fun _ => True) (fun _ => Iff.rfl)
  simp only [and_true] at h
  have hs := card_filter_split F a
  unfold count at hs
  omega

/-- Every other point has half its count among the rows avoiding `a`, so
those rows are again at most half. -/
theorem count_eq_two_mul {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : 2 * count F a ≤ F.card) {i : α} (hi : i ≠ a) :
    count F i = 2 * count (F.filter fun X => a ∉ X) i := by
  have h := card_filter_mem_eq hF ha hhalf (fun X => i ∈ X) (fun X => by simp [hi])
  have hs := card_filter_add_card_filter_not (s := F.filter fun X => i ∈ X) (fun X => a ∈ X)
  simp only [filter_filter] at hs
  unfold count
  rw [filter_filter]
  have e1 : (F.filter fun X => i ∈ X ∧ a ∈ X) = F.filter fun X => a ∈ X ∧ i ∈ X := by
    ext X; simp [and_comm]
  have e2 : (F.filter fun X => i ∈ X ∧ a ∉ X) = F.filter fun X => a ∉ X ∧ i ∈ X := by
    ext X; simp [and_comm]
  rw [e1, e2] at hs
  omega

theorem unionClosed_filter_notMem {F : Finset (Finset α)} (hF : UnionClosed F) (a : α) :
    UnionClosed (F.filter fun X => a ∉ X) := by
  intro A hA B hB
  simp only [mem_filter] at hA hB ⊢
  exact ⟨hF A hA.1 B hB.1, by simp [hA.2, hB.2]⟩

/-- The rows avoiding `a` keep every other point at most half. -/
theorem half_filter_notMem {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : ∀ i, 2 * count F i ≤ F.card) {i : α} (hi : i ≠ a) :
    2 * count (F.filter fun X => a ∉ X) i ≤ (F.filter fun X => a ∉ X).card := by
  have h1 := count_eq_two_mul hF ha (hhalf a) hi
  have h2 := card_eq_two_mul hF ha (hhalf a)
  have h3 := hhalf i
  omega

/-- Erasing `a` keeps the full row and the separation of other points. -/
theorem erase_mem_filter {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) (hhalf : 2 * count F a ≤ F.card) {X : Finset α} (hX : X ∈ F) :
    X.erase a ∈ F.filter fun X => a ∉ X := by
  refine mem_filter.mpr ⟨?_, notMem_erase a X⟩
  by_cases haX : a ∈ X
  · exact erase_mem_of_singleton hF ha hhalf hX haX
  · rwa [erase_eq_of_notMem haX]

/-- If the rows avoiding `a` are all subsets of `U.erase a`, then `F` is the
power set of `U`. This is the induction step that removes singleton rows
from the census. -/
theorem eq_powerset {F : Finset (Finset α)} (hF : UnionClosed F) {a : α}
    (ha : {a} ∈ F) {U : Finset α} (hFU : ∀ X ∈ F, X ⊆ U)
    (hG : (F.filter fun X => a ∉ X) = (U.erase a).powerset) : F = U.powerset := by
  ext S
  refine ⟨fun hS => mem_powerset.mpr (hFU S hS), fun hS => ?_⟩
  rw [mem_powerset] at hS
  by_cases haS : a ∈ S
  · have hE : S.erase a ∈ F := by
      have : S.erase a ∈ (U.erase a).powerset :=
        mem_powerset.mpr (erase_subset_erase a hS)
      rw [← hG] at this
      exact (mem_filter.mp this).1
    have := hF _ hE {a} ha
    rwa [union_comm, ← insert_eq, insert_erase haS] at this
  · have : S ∈ (U.erase a).powerset := mem_powerset.mpr (subset_erase.mpr ⟨hS, haS⟩)
    rw [← hG] at this
    exact (mem_filter.mp this).1

/-- A pair row with both points at most half: removing the pair keeps every
row containing it in the family. -/
theorem sdiff_pair_mem {F : Finset (Finset α)} (hF : UnionClosed F) {a b : α}
    (hp : {a, b} ∈ F) (ha : 2 * count F a ≤ F.card) (hb : 2 * count F b ≤ F.card)
    {Y : Finset α} (hY : Y ∈ F) (hpY : {a, b} ⊆ Y) : Y \ {a, b} ∈ F := by
  refine sdiff_mem hF hp ?_ hY hpY
  have hu := card_union_add_card_inter (F.filter fun X => a ∈ X) (F.filter fun X => b ∈ X)
  rw [← filter_or, ← filter_and] at hu
  have hc := card_filter_add_card_filter_not (s := F) (fun X => a ∈ X ∨ b ∈ X)
  have e1 : (F.filter fun X => ({a, b} : Finset α) ⊆ X) =
      F.filter fun X => a ∈ X ∧ b ∈ X := by
    ext X; simp [insert_subset_iff]
  have e2 : (F.filter fun X => Disjoint ({a, b} : Finset α) X) =
      F.filter fun X => ¬(a ∈ X ∨ b ∈ X) := by
    ext X; simp [disjoint_insert_left]
  rw [e1, e2]
  unfold count at ha hb
  omega

end Frankl.SmallRows
