import Mathlib

/-!
# Mixing lifted Heisenberg profiles

A noncommuting pair supplies the heavy and light coordinates of a
profile. Its third coordinate counts the joins between cosets.
-/

namespace Gillibert.PrimeFourth

theorem light_below_target {p : ℚ} (hp : 5 ≤ p) :
    3 * (p * (p ^ 2 + p - 1)) < p ^ 4 - 1 := by
  have hp₀ : 0 < p := by linarith
  have h : 0 < p * (p - 3) - 3 := by
    nlinarith [sq_nonneg (p - 5)]
  have h' : 0 < 3 * p - 1 := by linarith
  have hd := add_pos (mul_pos (pow_pos hp₀ 2) h) h'
  apply sub_pos.mp
  calc
    0 < p ^ 2 * (p * (p - 3) - 3) + (3 * p - 1) := hd
    _ = p ^ 4 - 1 - 3 * (p * (p ^ 2 + p - 1)) := by ring

theorem lift_profile_bounds {p : ℚ} (hp : 5 ≤ p) :
    let D := p * (p ^ 3 - p ^ 2 - p)
    let L := p * (p ^ 2 + p - 1)
    let J := p - 1
    let t := (p ^ 4 - 1) / 3
    D + L + J = 3 * t ∧ L < t ∧ J < t ∧ t < D := by
  dsimp
  have hL := light_below_target hp
  have hJL : p - 1 ≤ p * (p ^ 2 + p - 1) := by
    have hp₀ : 0 ≤ p := by linarith
    nlinarith [mul_nonneg hp₀ (sq_nonneg p), sq_nonneg (p - 1)]
  have hsum : p * (p ^ 3 - p ^ 2 - p) + p * (p ^ 2 + p - 1) + (p - 1) =
      p ^ 4 - 1 := by ring
  exact ⟨by rw [hsum]; ring, by linarith, by linarith, by linarith⟩

theorem lift_profile_bounds_three :
    (54 : ℚ) + 24 + 2 = 3 * (80 / 3) ∧ 24 < (80 : ℚ) / 3 ∧
      2 < (80 : ℚ) / 3 ∧ (80 : ℚ) / 3 < 54 := by
  norm_num

theorem triangle_mix {D L J t : ℚ} (hs : D + L + J = 3 * t) :
    D + J + L = 3 * t ∧ L + D + J = 3 * t ∧ J + L + D = 3 * t := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem fork_mix {D L J t : ℚ}
    (hs : D + L + J = 3 * t) (hL : L < t) (hD : t < D) :
    ∃ A B : ℚ, 0 < A ∧ 0 < B ∧
      A * D + A * D + B * L + B * L = (2 * A + 2 * B) * t ∧
      A * L + A * J + B * D + B * J = (2 * A + 2 * B) * t ∧
      A * J + A * L + B * J + B * D = (2 * A + 2 * B) * t := by
  refine ⟨t - L, D - t, sub_pos.mpr hL, sub_pos.mpr hD, ?_, ?_, ?_⟩
  · ring
  · linear_combination (D - L) * hs
  · linear_combination (D - L) * hs

#print axioms lift_profile_bounds
#print axioms lift_profile_bounds_three
#print axioms triangle_mix
#print axioms fork_mix

end Gillibert.PrimeFourth
