import Mathlib

/-!
# Balancing rotation and reflection blocks

The numerical mixing and complementary rank bounds in G8.
-/

namespace Gillibert

theorem dihedral_block_mix (N a b m h d l : ℚ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 2 ≤ m) (hh : 2 ≤ h)
    (hNa : N - a = a * (m - 1)) (hNb : N - b = b * (h - 1))
    (hd : 1 ≤ d) (hl : 1 ≤ l) (hdm : d ≤ m - 1) (hlh : l ≤ h - 1) :
    ∃ β γ : ℚ, 0 < β ∧ 0 < γ ∧ β ≤ 1 / a ∧ γ ≤ 1 / b ∧
      β * (N - a) + γ * (b - 1) = d ∧ β * (a - 1) + γ * (N - b) = l := by
  let x := N - a
  let y := N - b
  have hxa : a ≤ x := by
    dsimp [x]
    rw [hNa]
    nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr hm)]
  have hyb : b ≤ y := by
    dsimp [y]
    rw [hNb]
    nlinarith [mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hh)]
  let D := x * y - (a - 1) * (b - 1)
  have hD : 0 < D := by
    have h₁ := mul_le_mul hxa hyb (by linarith : 0 ≤ b) (by linarith : 0 ≤ x)
    dsimp [D]
    linarith
  let β := (d * y - l * (b - 1)) / D
  let γ := (l * x - d * (a - 1)) / D
  have hβ : 0 < β := by
    have h₂ : l * b ≤ y := by
      dsimp [y]
      rw [hNb, mul_comm l b]
      exact mul_le_mul_of_nonneg_left hlh (by linarith)
    have h₃ := mul_nonneg (show 0 ≤ d - 1 by linarith) (show 0 ≤ y by linarith)
    have h₄ := mul_lt_mul_of_pos_left (show b - 1 < b by linarith) (show 0 < l by linarith)
    exact div_pos (by nlinarith) hD
  have hγ : 0 < γ := by
    have h₁ : d * a ≤ x := by
      dsimp [x]
      rw [hNa, mul_comm d a]
      exact mul_le_mul_of_nonneg_left hdm (by linarith)
    have h₂ := mul_nonneg (show 0 ≤ l - 1 by linarith) (show 0 ≤ x by linarith)
    have h₃ := mul_lt_mul_of_pos_left (show a - 1 < a by linarith) (show 0 < d by linarith)
    exact div_pos (by nlinarith) hD
  have hrot : β * x + γ * (b - 1) = d := by
    dsimp only [β, γ]
    field_simp [hD.ne']
    dsimp only [D]
    ring
  have href : β * (a - 1) + γ * y = l := by
    dsimp only [β, γ]
    field_simp [hD.ne']
    dsimp only [D]
    ring
  refine ⟨β, γ, hβ, hγ, ?_, ?_, hrot, href⟩
  · rw [le_div_iff₀ (show 0 < a by linarith)]
    apply (mul_le_mul_iff_of_pos_right (show 0 < m - 1 by linarith)).mp
    have h₁ := mul_nonneg hγ.le (show 0 ≤ b - 1 by linarith)
    have h₂ : β * x ≤ m - 1 := by linarith
    simpa only [x, mul_assoc, hNa, one_mul] using h₂
  · rw [le_div_iff₀ (show 0 < b by linarith)]
    apply (mul_le_mul_iff_of_pos_right (show 0 < h - 1 by linarith)).mp
    have h₁ := mul_nonneg hβ.le (show 0 ≤ a - 1 by linarith)
    have h₂ : γ * y ≤ h - 1 := by linarith
    simpa only [y, mul_assoc, hNb, one_mul] using h₂

theorem complement_rank_multiple (p x : ℚ) (hp : 0 ≤ p) (hx : 1 ≤ x) :
    1 / (p + 1) ≤ x / (p + x) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_nonneg hp (show 0 ≤ x - 1 by linarith)]

theorem reflection_rank_single (p δ : ℚ) (hp : 1 ≤ p) (hδ : δ < 1) :
    1 / (2 * p) ≤ (1 - δ / 2) / (p + 1 - δ) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_nonneg (show 0 ≤ p - 1 by linarith) (show 0 ≤ 1 - δ by linarith)]

theorem rotation_rank_central (m p γ ε : ℚ) (hm : 2 ≤ m) (hp : 0 ≤ p)
    (hp' : p + 1 ≤ m / 2) (hγ : γ ≤ 1 / 2) (hε : γ ≤ ε) (hε' : ε < 1) :
    1 / (m - 1) ≤ (1 - γ) / (p + 1 - ε) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_nonneg (show 0 ≤ m - 2 by linarith) (show 0 ≤ 1 / 2 - γ by linarith)]

#print axioms dihedral_block_mix
#print axioms complement_rank_multiple
#print axioms reflection_rank_single
#print axioms rotation_rank_central

end Gillibert
