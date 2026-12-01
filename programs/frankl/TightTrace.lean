import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Tight traces in half-frequency families

Fix a point set `V` and weights `w ≥ 0` on it. Split a family `F` by the
part `Y = X \ V` of each row outside `V`; the fibre over `Y` is the family
of traces `X ∩ V`. The weighted excess of `F` over half frequency on `V`
is the sum of `val w V` over the fibres. If every point of `V` is at most
half and every fibre has nonnegative value, every fibre has value zero.

In a union-closed family each fibre is union-closed and closed under
unions with the rows inside `V`, which is the range of families a finite
certificate has to cover.
-/

namespace Frankl.TightTrace

open Finset

variable {α : Type*} [DecidableEq α]

def UnionClosed (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def count (F : Finset (Finset α)) (i : α) : ℕ :=
  (F.filter fun A => i ∈ A).card

/-- Traces on `V` of the rows whose part outside `V` is `Y`. -/
def fibre (F : Finset (Finset α)) (V Y : Finset α) : Finset (Finset α) :=
  (F.filter fun X => X \ V = Y).image (· ∩ V)

/-- Twice the weighted excess of a family on `V` over half frequency. -/
def val (w : α → ℤ) (V : Finset α) (K : Finset (Finset α)) : ℤ :=
  ∑ S ∈ K, (2 * ∑ i ∈ S, w i - ∑ i ∈ V, w i)

theorem mem_fibre {F : Finset (Finset α)} {V Y S : Finset α} :
    S ∈ fibre F V Y ↔ ∃ X ∈ F, X \ V = Y ∧ X ∩ V = S := by
  simp [fibre, and_assoc]

/-- Unions of rows act on fibres. -/
theorem union_mem_fibre {F : Finset (Finset α)} (hF : UnionClosed F) {V Y Z S T : Finset α}
    (hS : S ∈ fibre F V Y) (hT : T ∈ fibre F V Z) : S ∪ T ∈ fibre F V (Y ∪ Z) := by
  obtain ⟨X, hX, rfl, rfl⟩ := mem_fibre.mp hS
  obtain ⟨X', hX', rfl, rfl⟩ := mem_fibre.mp hT
  exact mem_fibre.mpr ⟨X ∪ X', hF X hX X' hX', union_sdiff_distrib _ _ _,
    union_inter_distrib_right _ _ _⟩

theorem unionClosed_fibre {F : Finset (Finset α)} (hF : UnionClosed F) (V Y : Finset α) :
    UnionClosed (fibre F V Y) := by
  intro S hS T hT
  simpa using union_mem_fibre hF hS hT

/-- Each fibre absorbs unions with the rows inside `V`. -/
theorem union_mem_fibre_of_subset {F : Finset (Finset α)} (hF : UnionClosed F)
    {V Y S T : Finset α} (hS : S ∈ fibre F V Y) (hT : T ∈ F) (hTV : T ⊆ V) :
    S ∪ T ∈ fibre F V Y := by
  have h : T ∈ fibre F V ∅ :=
    mem_fibre.mpr ⟨T, hT, sdiff_eq_empty_iff_subset.mpr hTV, inter_eq_left.mpr hTV⟩
  simpa using union_mem_fibre hF hS h

/-- The fibre over the empty outside part is the set of rows inside `V`. -/
theorem mem_fibre_empty {F : Finset (Finset α)} {V S : Finset α} :
    S ∈ fibre F V ∅ ↔ S ∈ F ∧ S ⊆ V := by
  rw [mem_fibre]
  constructor
  · rintro ⟨X, hX, hXV, rfl⟩
    have h := sdiff_eq_empty_iff_subset.mp hXV
    rw [inter_eq_left.mpr h]
    exact ⟨hX, h⟩
  · rintro ⟨hS, hSV⟩
    exact ⟨S, hS, sdiff_eq_empty_iff_subset.mpr hSV, inter_eq_left.mpr hSV⟩

theorem sum_val_fibre (F : Finset (Finset α)) (V : Finset α) (w : α → ℤ) :
    ∑ Y ∈ F.image (· \ V), val w V (fibre F V Y) =
      ∑ X ∈ F, (2 * ∑ i ∈ X ∩ V, w i - ∑ i ∈ V, w i) := by
  rw [← sum_fiberwise_of_maps_to (g := fun X => X \ V) (t := F.image (· \ V))
    (fun X hX => mem_image_of_mem _ hX)]
  refine sum_congr rfl fun Y _ => ?_
  unfold val fibre
  rw [sum_image]
  intro X hX X' hX' h
  have hX := (mem_filter.mp hX).2
  have hX' := (mem_filter.mp hX').2
  simp only at h
  rw [← sdiff_union_inter X V, ← sdiff_union_inter X' V, hX, hX', h]

theorem sum_inter_weight (F : Finset (Finset α)) (V : Finset α) (w : α → ℤ) :
    ∑ X ∈ F, ∑ i ∈ X ∩ V, w i = ∑ i ∈ V, w i * count F i := by
  have h (X : Finset α) : ∑ i ∈ X ∩ V, w i = ∑ i ∈ V, if i ∈ X then w i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- Twice the weighted excess of `F` on `V` is nonpositive under the half bound. -/
theorem sum_val_fibre_nonpos {F : Finset (Finset α)} {V : Finset α} {w : α → ℤ}
    (hw : ∀ i ∈ V, 0 ≤ w i) (hhalf : ∀ i ∈ V, 2 * count F i ≤ F.card) :
    ∑ Y ∈ F.image (· \ V), val w V (fibre F V Y) ≤ 0 := by
  rw [sum_val_fibre, sum_sub_distrib, ← mul_sum, sum_inter_weight, sum_const, nsmul_eq_mul,
    mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_nonpos fun i hi => ?_
  have h1 : (2 * count F i : ℤ) ≤ F.card := by exact_mod_cast hhalf i hi
  nlinarith [hw i hi]

/-- **Tight traces.** If every point of `V` is at most half and no fibre
has negative value, every fibre has value zero. -/
theorem val_fibre_eq_zero {F : Finset (Finset α)} {V : Finset α} {w : α → ℤ}
    (hw : ∀ i ∈ V, 0 ≤ w i) (hhalf : ∀ i ∈ V, 2 * count F i ≤ F.card)
    (hK : ∀ Y ∈ F.image (· \ V), 0 ≤ val w V (fibre F V Y)) :
    ∀ Y ∈ F.image (· \ V), val w V (fibre F V Y) = 0 :=
  (sum_eq_zero_iff_of_nonneg hK).mp
    (le_antisymm (sum_val_fibre_nonpos hw hhalf) (sum_nonneg hK))

/-- The rows inside `V` form a tight family as soon as one exists. -/
theorem val_fibre_empty_eq_zero {F : Finset (Finset α)} {V : Finset α} {w : α → ℤ}
    (hw : ∀ i ∈ V, 0 ≤ w i) (hhalf : ∀ i ∈ V, 2 * count F i ≤ F.card)
    (hK : ∀ Y ∈ F.image (· \ V), 0 ≤ val w V (fibre F V Y))
    {B : Finset α} (hB : B ∈ F) (hBV : B ⊆ V) : val w V (fibre F V ∅) = 0 :=
  val_fibre_eq_zero hw hhalf hK ∅
    (mem_image.mpr ⟨B, hB, sdiff_eq_empty_iff_subset.mpr hBV⟩)

end Frankl.TightTrace
