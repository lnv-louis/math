import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Independent union entropy via size moments

An exponential-moment bound for the size of a uniform row certifies an entropy
gap for the independent union law. The final result takes the average-size
inequality as a hypothesis, so it does not depend on a formalization of Reimer.
-/

open Finset

namespace Frankl.EntropyGap

variable {α β : Type*}

noncomputable def entropy (s : Finset β) (q : β → ℝ) : ℝ :=
  -∑ x ∈ s, q x * Real.log (q x)

theorem entropy_le_log_sum_exp_sub_mean
    (s : Finset β) (hs : s.Nonempty) (q t : β → ℝ)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hqsum : ∑ x ∈ s, q x = 1) :
    entropy s q ≤ Real.log (∑ x ∈ s, Real.exp (t x)) - ∑ x ∈ s, q x * t x := by
  let Z := ∑ x ∈ s, Real.exp (t x)
  have hZ : 0 < Z :=
    sum_pos (fun x _ => Real.exp_pos (t x)) hs
  have hterm (x : β) (hx : x ∈ s) :
      q x * (t x - Real.log Z - Real.log (q x)) ≤ Real.exp (t x) / Z - q x := by
    rcases eq_or_lt_of_le (hq x hx) with h0 | hp
    · simpa [← h0] using (div_nonneg (Real.exp_pos (t x)).le hZ.le)
    · have harg : 0 < Real.exp (t x) / (Z * q x) :=
        div_pos (Real.exp_pos (t x)) (mul_pos hZ hp)
      have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos harg) hp.le
      rw [Real.log_div (Real.exp_pos _).ne' (mul_pos hZ hp).ne', Real.log_exp,
        Real.log_mul hZ.ne' hp.ne', sub_add_eq_sub_sub] at hlog
      have heq : q x * (Real.exp (t x) / (Z * q x) - 1) =
          Real.exp (t x) / Z - q x := by
        field_simp [hZ.ne', hp.ne']
      rwa [heq] at hlog
  have h := sum_le_sum hterm
  change ∑ x ∈ s, q x * (t x - Real.log Z - Real.log (q x)) ≤
    ∑ x ∈ s, (Real.exp (t x) / Z - q x) at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hqsum, one_mul, ← sum_div] at h
  change _ ≤ Z / Z - 1 at h
  rw [div_self hZ.ne', sub_self] at h
  unfold entropy
  linarith only [h]

section Family

variable [DecidableEq α]

noncomputable def unionLaw (F : Finset (Finset α)) (A : Finset α) : ℝ :=
  (((F ×ˢ F).filter (fun P => P.1 ∪ P.2 = A)).card : ℝ) / (F.card : ℝ) ^ 2

noncomputable def frequency (F : Finset (Finset α)) (i : α) : ℝ :=
  ((F.filter (fun A => i ∈ A)).card : ℝ) / F.card

noncomputable def meanSize (F : Finset (Finset α)) : ℝ :=
  (∑ A ∈ F, (A.card : ℝ)) / F.card

private theorem sum_unionLaw_mul (F : Finset (Finset α))
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (f : Finset α → ℝ) :
    ∑ A ∈ F, unionLaw F A * f A =
      (∑ p ∈ F ×ˢ F, f (p.1 ∪ p.2)) / (F.card : ℝ) ^ 2 := by
  simp_rw [unionLaw, div_mul_eq_mul_div, ← sum_div]
  congr 1
  calc
    ∑ A ∈ F, (((F ×ˢ F).filter (fun p => p.1 ∪ p.2 = A)).card : ℝ) * f A =
        ∑ A ∈ F, ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 ∪ p.2 = A), f (p.1 ∪ p.2) := by
      refine sum_congr rfl fun A _ => ?_
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun p hp => congrArg f (mem_filter.mp hp).2.symm
    _ = _ := sum_fiberwise_of_maps_to (fun p hp => hF _ (mem_product.mp hp).1
      _ (mem_product.mp hp).2) _

private theorem card_eq_sum_mem [Fintype α] (A : Finset α) :
    (A.card : ℝ) = ∑ i : α, if i ∈ A then 1 else 0 := by
  have h : (univ.filter fun i => i ∈ A) = A := by ext i; simp
  rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]

private theorem sum_mem_eq_card (F : Finset (Finset α)) (i : α) :
    (∑ A ∈ F, if i ∈ A then (1 : ℝ) else 0) = (F.filter (fun A => i ∈ A)).card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem meanSize_eq_sum_frequency [Fintype α] (F : Finset (Finset α)) :
    meanSize F = ∑ i, frequency F i := by
  unfold meanSize frequency
  rw [← sum_div]
  congr 1
  calc
    ∑ A ∈ F, (A.card : ℝ) =
        ∑ A ∈ F, ∑ i : α, if i ∈ A then 1 else 0 :=
      sum_congr rfl fun A _ => card_eq_sum_mem A
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_mem_eq_card F i

private theorem sum_union_mem (F : Finset (Finset α)) (i : α) :
    (∑ p ∈ F ×ˢ F, if i ∈ p.1 ∪ p.2 then (1 : ℝ) else 0) =
      2 * (F.card : ℝ) * (F.filter (fun A => i ∈ A)).card -
        ((F.filter (fun A => i ∈ A)).card : ℝ) ^ 2 := by
  let A := F.filter (fun S => i ∈ S)
  let B := F.filter (fun S => i ∉ S)
  have hsplit : (A.card : ℝ) + B.card = F.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := F) (fun S => i ∈ S)
  have hsum : (∑ p ∈ F ×ˢ F, if i ∈ p.1 ∪ p.2 then (1 : ℝ) else 0) =
      (F.card : ℝ) ^ 2 - (B.card : ℝ) ^ 2 := by
    have hcompl : (F ×ˢ F).filter (fun p => i ∉ p.1 ∪ p.2) = B ×ˢ B := by
      ext p
      simp [B, and_assoc, and_left_comm]
    calc
      (∑ p ∈ F ×ˢ F, if i ∈ p.1 ∪ p.2 then (1 : ℝ) else 0) =
          ∑ p ∈ F ×ˢ F, (1 - if i ∉ p.1 ∪ p.2 then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun p _ => ?_
        by_cases h : i ∈ p.1 ∪ p.2 <;> simp [h]
      _ = _ := by
        rw [sum_sub_distrib, ← sum_filter, hcompl]
        simp [card_product, pow_two]
  change _ = 2 * (F.card : ℝ) * A.card - (A.card : ℝ) ^ 2
  rw [hsum, ← hsplit]
  ring

variable [Fintype α]

theorem mean_unionSize
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∑ A ∈ F, unionLaw F A * (A.card : ℝ) =
      ∑ i : α, (2 * frequency F i - frequency F i ^ 2) := by
  have hcard : (F.card : ℝ) ≠ 0 := by exact_mod_cast hN.card_ne_zero
  rw [sum_unionLaw_mul F hF,
    show (∑ p ∈ F ×ˢ F, ((p.1 ∪ p.2).card : ℝ)) =
        ∑ p ∈ F ×ˢ F, ∑ i : α, if i ∈ p.1 ∪ p.2 then 1 else 0 from
      sum_congr rfl fun p _ => card_eq_sum_mem (p.1 ∪ p.2),
    sum_comm, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_union_mem, frequency]
  field_simp

theorem gap_ge_size_tilt
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (p t : ℝ) (hp : ∀ i, frequency F i ≤ p) (ht : 0 ≤ t) :
    t * (2 - p) * meanSize F -
        Real.log ((∑ A ∈ F, Real.exp (t * (A.card : ℝ))) / F.card) ≤
      Real.log (F.card : ℝ) - entropy F (unionLaw F) := by
  have hcard : 0 < (F.card : ℝ) := by exact_mod_cast hN.card_pos
  have hq (A : Finset α) (_ : A ∈ F) : 0 ≤ unionLaw F A := by
    unfold unionLaw
    positivity
  have hmass : ∑ A ∈ F, unionLaw F A = 1 := by
    simpa [card_product, pow_two, div_self (mul_pos hcard hcard).ne'] using
      (sum_unionLaw_mul F hF (fun _ => 1))
  have h := entropy_le_log_sum_exp_sub_mean F hN (unionLaw F)
    (fun A => t * (A.card : ℝ)) hq hmass
  have hmean : (2 - p) * meanSize F ≤ ∑ A ∈ F, unionLaw F A * (A.card : ℝ) := by
    rw [mean_unionSize F hN hF, meanSize_eq_sum_frequency, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hi : 0 ≤ frequency F i := by unfold frequency; positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr (hp i)) hi]
  have hsum : (∑ A ∈ F, unionLaw F A * (t * (A.card : ℝ))) =
      t * ∑ A ∈ F, unionLaw F A * (A.card : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun A _ => by ring
  have hexp : 0 < ∑ A ∈ F, Real.exp (t * (A.card : ℝ)) :=
    sum_pos (fun A _ => Real.exp_pos _) hN
  rw [Real.log_div hexp.ne' hcard.ne']
  rw [hsum] at h
  linarith only [h, mul_le_mul_of_nonneg_left hmean ht]

theorem normalized_gap_of_size_moment
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hp : ∀ i, frequency F i ≤ 1 / 2)
    (hsize : Real.log (F.card : ℝ) / (2 * Real.log 2) ≤ meanSize F)
    (hmoment : Real.log ((∑ A ∈ F, Real.exp (Real.log (3 / 2) * (A.card : ℝ))) /
      F.card) ≤ meanSize F / 2) :
    ((3 / 2 * Real.log (3 / 2) - 1 / 2) / (2 * Real.log 2)) *
        Real.log (F.card : ℝ) ≤
      Real.log (F.card : ℝ) - entropy F (unionLaw F) := by
  have ht_nonneg : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
  have hcoef : 0 < 3 / 2 * Real.log (3 / 2 : ℝ) - 1 / 2 := by
    have h : Real.log (2 / 3 : ℝ) < (2 / 3 : ℝ) - 1 :=
      Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have ht := gap_ge_size_tilt F hN hF (1 / 2) (Real.log (3 / 2)) hp ht_nonneg
  have hbound := mul_le_mul_of_nonneg_left hsize hcoef.le
  calc
    _ = (3 / 2 * Real.log (3 / 2) - 1 / 2) *
        (Real.log (F.card : ℝ) / (2 * Real.log 2)) := by ring
    _ ≤ (3 / 2 * Real.log (3 / 2) - 1 / 2) * meanSize F := hbound
    _ ≤ _ := by linarith only [ht, hmoment]

end Family

end Frankl.EntropyGap

#print axioms Frankl.EntropyGap.normalized_gap_of_size_moment
