import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace Erdos552

def BozaBound (h : ℕ → ℕ) : Prop :=
  ∀ a b, 0 < a → 0 < b → b ≤ h a ∨ h (a + b) ≤ b

def ceilSqrt (n : ℕ) : ℕ := (n - 1).sqrt + 1

theorem ceilSqrt_le_iff {n b : ℕ} (hn : 0 < n) : ceilSqrt n ≤ b ↔ n ≤ b ^ 2 := by
  unfold ceilSqrt
  rw [← Nat.lt_iff_add_one_le, Nat.sqrt_lt']
  omega

theorem ceilSqrt_bozaBound : BozaBound ceilSqrt := by
  intro a b ha hb
  by_cases h : b ≤ ceilSqrt a
  · exact Or.inl h
  · right
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    have hsq := (ceilSqrt_le_iff ha).mp (le_refl (ceilSqrt a))
    have hle : ceilSqrt a ≤ c := by omega
    have hsquare := Nat.pow_le_pow_left hle 2
    rw [ceilSqrt_le_iff (by omega : 0 < a + c.succ), Nat.succ_eq_add_one]
    nlinarith

theorem bozaBound_max {g h : ℕ → ℕ} (hg : BozaBound g) (hh : BozaBound h) :
    BozaBound (fun n => max (g n) (h n)) := by
  intro a b ha hb
  rcases hg a b ha hb with hga | hgb
  · exact Or.inl (hga.trans (le_max_left ..))
  rcases hh a b ha hb with hha | hhb
  · exact Or.inl (hha.trans (le_max_right ..))
  exact Or.inr (max_le hgb hhb)

theorem lower_of_shifted_anchor {h : ℕ → ℕ} (bound : BozaBound h)
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (anchor : q + 1 ≤ h (n + q)) : q ≤ h n := by
  rcases bound n q hn hq with hlow | hhigh
  · exact hlow
  · omega

theorem saving_lt_half_of_shifted_anchor {h : ℕ → ℕ} (bound : BozaBound h)
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (hbelow : n + q ≤ q ^ 2)
    (step : h (n + 1) ≤ h n + 1)
    (anchor : q + 1 ≤ h (n + q) ∨ q + 1 ≤ h (n + q + 1)) :
    Real.sqrt (n : ℝ) - (h n : ℝ) < 1 / 2 := by
  have hfloor : q ≤ h n + 1 := by
    rcases anchor with ha | ha
    · exact (lower_of_shifted_anchor bound hn hq ha).trans (Nat.le_succ _)
    · exact (lower_of_shifted_anchor bound (Nat.succ_pos n) hq (by
        simpa [Nat.add_right_comm n 1 q] using ha)).trans step
  have hfloor' : (q : ℝ) ≤ (h n : ℝ) + 1 := by exact_mod_cast hfloor
  have hbelow' : (n : ℝ) + (q : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hbelow
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hs : Real.sqrt (n : ℝ) < (q : ℝ) - 1 / 2 := by
    apply (Real.sqrt_lt' (by linarith)).2
    nlinarith
  linarith

theorem saving_le_after_square {f : ℕ → ℕ} (mono : Monotone f)
    {q t : ℕ} (hq : 0 < q) (ht : 1 ≤ t) (anchor : q ^ 2 + q + 2 ≤ f (q ^ 2 + 1)) :
    ((q ^ 2 + t : ℕ) : ℝ) + Real.sqrt ((q ^ 2 + t : ℕ) : ℝ) - (f (q ^ 2 + t) : ℝ) ≤
      (t : ℝ) - 2 + (t : ℝ) / (2 * (q : ℝ)) := by
  have hp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hb := anchor.trans (mono (Nat.add_le_add_left ht (q ^ 2)))
  have hb' : (q : ℝ) ^ 2 + (q : ℝ) + 2 ≤ (f (q ^ 2 + t) : ℝ) := by exact_mod_cast hb
  have hs : Real.sqrt ((q : ℝ) ^ 2 + (t : ℝ)) ≤ (q : ℝ) + (t : ℝ) / (2 * (q : ℝ)) := by
    apply (Real.sqrt_le_left (by positivity)).2
    have he : 2 * (q : ℝ) * ((t : ℝ) / (2 * (q : ℝ))) = (t : ℝ) := by
      field_simp
    nlinarith [sq_nonneg ((t : ℝ) / (2 * (q : ℝ)))]
  push_cast
  linarith

theorem deficit_le_of_pencil_bound {n q h : ℕ} (hq : 2 ≤ q)
    (lower : (n - 1) / (q - 1) ≤ h) :
    Real.sqrt (n : ℝ) - (h : ℝ) ≤
      ((q : ℝ) + 1) * ((q : ℝ) - Real.sqrt (n : ℝ)) / ((q : ℝ) - 1) := by
  have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hp : 0 < (q : ℝ) - 1 := by linarith
  have hdiv := (Nat.div_lt_iff_lt_mul (by omega : 0 < q - 1)).mp
    (Nat.lt_succ_of_le lower)
  rw [Nat.succ_eq_add_one] at hdiv
  have hb : n ≤ (h + 1) * (q - 1) := by omega
  have hbCast : (n : ℝ) ≤ (((h + 1) * (q - 1) : ℕ) : ℝ) := by exact_mod_cast hb
  have hb' : (n : ℝ) ≤ ((h : ℝ) + 1) * ((q : ℝ) - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ q)]
      using hbCast
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
  apply (le_div_iff₀ hp).2
  nlinarith [sq_nonneg ((q : ℝ) - Real.sqrt (n : ℝ))]

theorem infinite_deficit_of_infinite_savings {L f : ℕ → ℝ} (bound : ∀ n, L n ≤ f n)
    {c : ℝ} (savings : Set.Infinite {n : ℕ | f n ≤ (n : ℝ) + Real.sqrt n - c}) :
    Set.Infinite {n : ℕ | c ≤ (n : ℝ) + Real.sqrt n - L n} := by
  apply savings.mono
  intro n hn
  change f n ≤ (n : ℝ) + Real.sqrt n - c at hn
  change c ≤ (n : ℝ) + Real.sqrt n - L n
  linarith [bound n]

theorem square_block_lower_of_anchor_band {h : ℕ → ℕ} (bound : BozaBound h)
    {q : ℕ} (hq : 2 ≤ q)
    (anchors : ∀ m, q ^ 2 - q + 1 ≤ m → m ≤ q ^ 2 + 1 → q + 1 ≤ h m)
    {n : ℕ} (hl : (q - 1) ^ 2 ≤ n) (hr : n ≤ q ^ 2) : q ≤ h n := by
  have hq' : (q - 1) + 1 = q := by omega
  have hs : (q - 1) ^ 2 + q + q = q ^ 2 + 1 := calc
    _ = ((q - 1) + 1) ^ 2 + 1 := by rw [add_sq]; simp only [Nat.mul_one, one_pow]; omega
    _ = _ := by rw [hq']
  have hp : 0 < n := by
    have hone : 1 ≤ q - 1 := by omega
    exact (Nat.pow_le_pow_left hone 2).trans hl
  by_cases hm : q ^ 2 - q + 1 ≤ n
  · exact le_trans (by omega) (anchors n hm (by omega))
  · rcases bound n q hp (by omega) with hq' | hq'
    · exact hq'
    · have := anchors (n + q) (by omega) (by omega)
      omega

theorem ceilSqrt_step (n : ℕ) (hn : 0 < n) :
    ceilSqrt n ≤ ceilSqrt (n + 1) ∧ ceilSqrt (n + 1) ≤ ceilSqrt n + 1 := by
  have hs := (ceilSqrt_le_iff (n := n + 1) (by omega)).mp (le_refl (ceilSqrt (n + 1)))
  have ht := (ceilSqrt_le_iff hn).mp (le_refl (ceilSqrt n))
  constructor
  · exact (ceilSqrt_le_iff hn).mpr (by omega)
  · apply (ceilSqrt_le_iff (by omega)).mpr
    calc
      n + 1 ≤ ceilSqrt n ^ 2 + 1 := Nat.add_le_add_right ht 1
      _ ≤ (ceilSqrt n + 1) ^ 2 := by rw [add_sq]; simp

theorem clamp_step {h : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (h₁ : h n ≤ h (n+1) + 1) (h₂ : h (n+1) ≤ h n + 1) :
    max (h n) (ceilSqrt n) ≤ max (h (n+1)) (ceilSqrt (n+1)) + 1 ∧
    max (h (n+1)) (ceilSqrt (n+1)) ≤ max (h n) (ceilSqrt n) + 1 := by
  obtain ⟨hc₁, hc₂⟩ := ceilSqrt_step n hn
  constructor <;> apply max_le <;> omega

theorem height_between {z : ℕ → ℤ}
    (step : ∀ i, z i - 1 ≤ z (i + 1) ∧ z (i + 1) ≤ z i + 1)
    {a b : ℕ} (hab : a ≤ b) :
    z a - ((b - a : ℕ) : ℤ) ≤ z b ∧ z b ≤ z a + ((b - a : ℕ) : ℤ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hsub : b + 1 - a = b - a + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
    obtain ⟨hl, hu⟩ := step b
    omega

theorem superlevel_between_anchors {z : ℕ → ℤ}
    (step : ∀ i, z i - 1 ≤ z (i + 1) ∧ z (i + 1) ≤ z i + 1)
    {a n b : ℕ} (han : a ≤ n) (hnb : n ≤ b) {k : ℤ}
    (hz : k ≤ z n) (ha : z a = 0) (hb : z b = -1) :
    (a : ℤ) + k ≤ n ∧ (n : ℤ) + k + 1 ≤ b := by
  obtain ⟨_, hleft⟩ := height_between step han
  obtain ⟨hright, _⟩ := height_between step hnb
  omega

end Erdos552
