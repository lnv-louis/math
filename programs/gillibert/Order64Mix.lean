import Mathlib

/-! Deletion rows with unequal color sizes, used by the order-64 census. -/

namespace Gillibert

open Finset

/-- The sparse lift of a deletion on `h` vertices uses at most the
fair per-edge rate of the deleted color. -/
theorem cosetDeletion_rate_lt {h q inside outside : ℚ}
    (hq : 1 ≤ q) (hh : 1 < h) (hi : inside ≤ h - 1) (ho : 1 ≤ outside) :
    (q - 1) * inside < q * (h - 1) * outside := by
  calc
    (q - 1) * inside ≤ (q - 1) * (h - 1) := mul_le_mul_of_nonneg_left hi (by linarith)
    _ < q * (h - 1) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
    _ ≤ q * (h - 1) * outside := le_mul_of_one_le_right (by positivity) ho

/-- Scaling each row by the reciprocal of its deficit cancels exactly
one unit in every column, even when the columns are unequal-size colors
and the entries are rates per edge rather than counts per color. -/
theorem deletionRates_mix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (low high : ι → ℚ) (h : ∀ i, low i < high i) :
    ∃ w : ι → ℚ, (∀ i, 0 < w i) ∧
      ∀ j, (∑ i, w i * (if i = j then low i else high i)) =
        (∑ i, w i * high i) - 1 := by
  let w := fun i => (high i - low i)⁻¹
  have hw : ∀ i, 0 < high i - low i := fun i => sub_pos.mpr (h i)
  refine ⟨w, fun i => inv_pos.mpr (hw i), fun j => ?_⟩
  have hrow (i : ι) :
      w i * (if i = j then low i else high i) =
        w i * high i - (if i = j then 1 else 0) := by
    split_ifs with hij
    · rw [← inv_mul_cancel₀ (hw i).ne']
      change _ = _ - (high i - low i)⁻¹ * (high i - low i)
      ring
    · simp
  simp [hrow, sum_sub_distrib]

/-- The fourth forward difference has constant drift. -/
theorem quartic_shift {R : Type*} [CommRing R] (a b c d e t : R) :
    let g := fun x : R => a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e
    g t - 4 * g (t + 1) + 6 * g (t + 2) - 4 * g (t + 3) + g (t + 4) = 24 * a := by
  dsimp
  ring

end Gillibert
