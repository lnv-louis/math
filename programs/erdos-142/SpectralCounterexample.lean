import Mathlib

namespace Erdos142Spectral

open Filter Finset
open scoped Topology

noncomputable section

def spectrum {p : ℕ} [NeZero p] (E : Finset (ZMod p)) (ξ : ZMod p → ZMod p) : ℝ :=
  let α := (E.card : ℝ) / (p : ℝ)
  let f := fun x : ZMod p => (if x ∈ E then (1 : ℝ) else 0) - α
  ∑ h : ZMod p,
    ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

def graphEnergy {p : ℕ} [NeZero p] (ξ : ZMod p → ZMod p) : ℕ := by
  classical
  exact ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
    (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
      ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card

def SpectralCore : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 M →
      (∃ (p : ℕ) (_ : Fact p.Prime) (ξ : ZMod p → ZMod p),
        2 * M < p ∧ p ≤ 4 * M ∧
        let E := S.image (fun x : ℕ => (x : ZMod p))
        let α := (E.card : ℝ) / (p : ℝ)
        let Sp := spectrum E ξ
        E.card = S.card ∧
          ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 * Sp ∧
          Sp ^ 4 ≤ (p : ℝ) ^ 9 * (graphEnergy ξ : ℝ)) →
      (S.card : ℝ) ≤ C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε)

private def corr {p : ℕ} [NeZero p] (E : Finset (ZMod p)) (h : ZMod p) : ℝ :=
  ∑ x : ZMod p, ((if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / p) *
    ((if x + h ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / p)

private theorem spectrum_zero {p : ℕ} [NeZero p] (E : Finset (ZMod p)) :
    spectrum E (fun _ => 0) = ∑ h : ZMod p, corr E h ^ 2 := by
  unfold spectrum corr
  simp only [mul_zero, ZMod.val_zero, Nat.cast_zero, zero_div, Complex.exp_zero, mul_one,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem energy_zero {p : ℕ} [NeZero p] :
    graphEnergy (fun _ : ZMod p => 0) = p ^ 3 := by
  classical
  unfold graphEnergy
  let e : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p × ZMod p :=
    fun t => (t.1, t.2.1, t.2.2, t.1 + t.2.1 - t.2.2)
  calc
    _ = (univ : Finset (ZMod p × ZMod p × ZMod p)).card := by
      symm
      refine card_bij (fun t _ => e t) ?_ ?_ ?_
      · intro t _
        simp [e]
      · intro a _ b _ hab
        exact congrArg (fun r => (r.1, r.2.1, r.2.2.1)) hab
      · rintro ⟨a, b, c, d⟩ hd
        have h : a + b = c + d := (mem_filter.mp hd).2.1
        exact ⟨(a, b, c), mem_univ _, by simp [e, h, add_comm c d]⟩
    _ = p ^ 3 := by simp [pow_succ, mul_assoc]

private theorem corr_formula {p : ℕ} [NeZero p] (E : Finset (ZMod p)) (h : ZMod p) :
    corr E h = (((univ : Finset (ZMod p)).filter (fun x => x ∈ E ∧ x + h ∈ E)).card : ℝ)
      - (E.card : ℝ) ^ 2 / p := by
  classical
  let g : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
  let α : ℝ := (E.card : ℝ) / p
  change ∑ x : ZMod p, (g x - α) * (g (x + h) - α) = _
  have hg : ∑ x : ZMod p, g x = E.card := by simp [g]
  have hShift : ∑ x : ZMod p, g (x + h) = E.card := by
    rw [← hg]
    exact Equiv.sum_comp (Equiv.addRight h) g
  have hProd : ∑ x : ZMod p, g x * g (x + h) =
      (((univ : Finset (ZMod p)).filter (fun x => x ∈ E ∧ x + h ∈ E)).card : ℝ) := by
    calc
      _ = ∑ x : ZMod p, if x ∈ E ∧ x + h ∈ E then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ E <;> by_cases hy : x + h ∈ E <;> simp [g, hx, hy]
      _ = _ := by rw [← sum_filter]; simp
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul, hProd, hg, hShift]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  dsimp [α]
  field_simp; ring

private theorem interval_card {M p : ℕ} (hp : M < p) :
    ((Icc 1 M).image (fun x : ℕ => (x : ZMod p))).card = M := by
  rw [card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro x hx y hy hxy
    have hx' := (mem_Icc.mp hx).2
    have hy' := (mem_Icc.mp hy).2
    simpa [ZMod.val_natCast_of_lt (hx'.trans_lt hp),
      ZMod.val_natCast_of_lt (hy'.trans_lt hp)] using congrArg ZMod.val hxy

private theorem overlap {M p h : ℕ} [NeZero p] (hp : M < p) (hh : h ≤ M) :
    M - h ≤ ((univ : Finset (ZMod p)).filter (fun x =>
      x ∈ (Icc 1 M).image (fun x : ℕ => (x : ZMod p)) ∧
      x + (h : ZMod p) ∈ (Icc 1 M).image (fun x : ℕ => (x : ZMod p)))).card := by
  rw [← interval_card (show M - h < p by omega)]
  apply card_le_card
  intro x hx
  rcases mem_image.mp hx with ⟨a, ha, rfl⟩
  have ha' := mem_Icc.mp ha
  refine mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨a, mem_Icc.mpr ⟨ha'.1, by omega⟩, rfl⟩, ?_⟩
  exact mem_image.mpr ⟨a + h, mem_Icc.mpr ⟨by omega, by omega⟩, Nat.cast_add a h⟩

theorem not_spectralCore : ¬ SpectralCore := by
  classical
  intro h
  obtain ⟨C, c, ε, hC, hc, hε, hEv⟩ := h
  have ht : Tendsto (fun M : ℕ => C * Real.exp (-c * Real.log (M : ℝ) ^ ε)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun M : ℕ => Real.log (M : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hmul : Tendsto (fun M : ℕ => -c * Real.log (M : ℝ) ^ ε) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).mpr hlog
    have hexp : Tendsto (fun M : ℕ => Real.exp (-c * Real.log (M : ℝ) ^ ε)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa using hexp.const_mul C
  have hSmall := (tendsto_order.mp ht).2 1 zero_lt_one
  obtain ⟨M, hM, hM1, hSmallM⟩ := (hEv.and ((eventually_ge_atTop 1).and hSmall)).exists
  obtain ⟨p, hp, hp2, hp4⟩ := Nat.bertrand (2 * M) (by omega)
  let hPrime : Fact p.Prime := ⟨hp⟩
  let hNZ : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset ℕ := Icc 1 M
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  let α : ℝ := (E.card : ℝ) / p
  let Sp := spectrum E (fun _ => 0)
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2R : (2 : ℝ) * M < p := by exact_mod_cast hp2
  have hE : E.card = M := interval_card (by omega)
  have hS : S.card = M := by dsimp [S]; rw [Nat.card_Icc]; omega
  have hαp : α * p = M := by simp [α, hE, hpR.ne']
  have hα : 0 ≤ α ∧ α ≤ 1 := by
    dsimp [α]
    rw [hE]
    exact ⟨by positivity, (div_le_one hpR).mpr (by linarith)⟩
  have hLower : (M : ℝ) ^ 3 / 64 ≤ Sp := by
    let U : Finset (ZMod p) := (range (M / 4 + 1)).image (fun x : ℕ => (x : ZMod p))
    have hU : U.card = M / 4 + 1 := by
      rw [card_image_of_injOn, card_range]
      intro a ha b hb hab
      have ha' := mem_range.mp ha
      have hb' := mem_range.mp hb
      simpa [ZMod.val_natCast_of_lt (show a < p by omega),
        ZMod.val_natCast_of_lt (show b < p by omega)] using congrArg ZMod.val hab
    have hUreal : (M : ℝ) / 4 ≤ U.card := by
      have hnat : M ≤ 4 * (M / 4 + 1) := by omega
      have hr : (M : ℝ) ≤ 4 * ((M / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hU]
      linarith
    have hEach : ∀ h ∈ U, (M : ℝ) / 4 ≤ corr E h := by
      intro h hh
      rcases mem_image.mp hh with ⟨j, hj, rfl⟩
      have hj4 : 4 * j ≤ M := by have := mem_range.mp hj; omega
      have hjM : j ≤ M := by omega
      have ho := overlap (p := p) (show M < p by omega) hjM
      have hoR : ((M - j : ℕ) : ℝ) ≤
          (((univ : Finset (ZMod p)).filter
            (fun x => x ∈ E ∧ x + (j : ZMod p) ∈ E)).card : ℝ) := by
        exact_mod_cast ho
      have hsq : (M : ℝ) ^ 2 / p ≤ (M : ℝ) / 2 := by
        apply (div_le_iff₀ hpR).mpr
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ M by positivity) (show (0 : ℝ) ≤ p - 2 * M by linarith)]
      have hjR : 4 * (j : ℝ) ≤ M := by exact_mod_cast hj4
      rw [corr_formula, hE]
      rw [Nat.cast_sub hjM] at hoR
      linarith
    calc
      (M : ℝ) ^ 3 / 64 = ((M : ℝ) / 4) * ((M : ℝ) / 4) ^ 2 := by ring
      _ ≤ (U.card : ℝ) * ((M : ℝ) / 4) ^ 2 := by gcongr
      _ = ∑ h ∈ U, ((M : ℝ) / 4) ^ 2 := by simp
      _ ≤ ∑ h ∈ U, corr E h ^ 2 := by
        apply sum_le_sum
        intro h hh
        exact pow_le_pow_left₀ (by positivity) (hEach h hh) _
      _ ≤ Sp := by
        change _ ≤ spectrum E (fun _ => 0)
        rw [spectrum_zero]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  have hUpper : Sp ≤ (p : ℝ) ^ 3 := by
    change spectrum E (fun _ => 0) ≤ _
    rw [spectrum_zero]
    have hterm (x : ZMod p) : |(if x ∈ E then (1 : ℝ) else 0) - α| ≤ 1 := by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hα.1, hα.2]
    have hCorr (h : ZMod p) : |corr E h| ≤ p := by
      calc
        _ ≤ ∑ x : ZMod p, |((if x ∈ E then (1 : ℝ) else 0) - α) *
            ((if x + h ∈ E then (1 : ℝ) else 0) - α)| := by
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          apply sum_le_sum
          intro x _
          rw [abs_mul]
          exact mul_le_one₀ (hterm x) (abs_nonneg _) (hterm (x + h))
        _ = p := by simp
    calc
      _ ≤ ∑ _h : ZMod p, (p : ℝ) ^ 2 := by
        apply sum_le_sum
        intro h _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hCorr h) _
      _ = (p : ℝ) ^ 3 := by simp; ring
  have hFour : α ^ 4 * (p : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    calc
      _ = α ^ 2 * (α * (p : ℝ)) ^ 2 := by ring
      _ ≤ 1 ^ 2 * (M : ℝ) ^ 2 := by
        rw [hαp]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα.1 hα.2 _) (by positivity)
      _ = _ := by ring
  have hAbs : |(M : ℝ) - α ^ 4 * (p : ℝ) ^ 2| ≤ (M : ℝ) ^ 2 := by
    rw [abs_le]
    constructor
    · linarith
    · have hn : 0 ≤ α ^ 4 * (p : ℝ) ^ 2 := by positivity
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ M by positivity) (show (0 : ℝ) ≤ M - 1 by linarith)]
  have hComb : ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤
      (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 * Sp := by
    rw [hE]
    calc
      _ = |(M : ℝ) - α ^ 4 * (p : ℝ) ^ 2| ^ 8 := by
        rw [← abs_pow, abs_of_nonneg (by positivity)]
      _ ≤ ((M : ℝ) ^ 2) ^ 8 := by gcongr
      _ ≤ (3 : ℝ) ^ 8 * (M : ℝ) ^ 13 * ((M : ℝ) ^ 3 / 64) := by
        ring_nf
        nlinarith [show (0 : ℝ) ≤ (M : ℝ) ^ 16 by positivity]
      _ ≤ _ := by gcongr; linarith
  have hEnergy : Sp ^ 4 ≤ (p : ℝ) ^ 9 * (graphEnergy (fun _ : ZMod p => 0) : ℝ) := by
    rw [energy_zero, Nat.cast_pow]
    calc
      _ ≤ ((p : ℝ) ^ 3) ^ 4 := by gcongr; unfold Sp spectrum; positivity
      _ = _ := by ring
  have hBound := hM S (show S ⊆ Icc 1 M from Subset.rfl)
    ⟨p, hPrime, fun _ => 0, hp2, by omega, hE.trans hS.symm, hComb, hEnergy⟩
  rw [hS] at hBound
  have hlt := mul_lt_mul_of_pos_right hSmallM (show (0 : ℝ) < M by linarith)
  linarith only [hBound, (show C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) < M by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hlt)]

end

end Erdos142Spectral

#print axioms Erdos142Spectral.not_spectralCore
