import Mathlib.Algebra.BigOperators.Ring.Finset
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

section AllCoordinates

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

end AllCoordinates

/-- Number of rows having trace `B` on the retained coordinates `S`. -/
def traceCount (F : Finset (Finset α)) (S B : Finset α) : ℕ :=
  (F.filter (fun A => A ∩ S = B)).card

private theorem traceCount_pos (F : Finset (Finset α)) (S A : Finset α) (hA : A ∈ F) :
    0 < (traceCount F S (A ∩ S) : ℝ) := by
  have h : 0 < traceCount F S (A ∩ S) := by
    exact card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, rfl⟩⟩
  exact_mod_cast h

/-- A signed linear tilt normalized over the realized trace support. -/
theorem entropy_le_realized_trace_tilt
    (F : Finset (Finset α)) (hN : F.Nonempty) (S : Finset α)
    (q : Finset α → ℝ) (hq : ∀ A ∈ F, 0 ≤ q A) (hqsum : ∑ A ∈ F, q A = 1)
    (w : α → ℝ) :
    entropy F q ≤
      Real.log (∑ B ∈ F.image (fun A => A ∩ S), Real.exp (∑ i ∈ B, w i)) -
      ∑ A ∈ F, q A * ((∑ i ∈ A ∩ S, w i) - Real.log (traceCount F S (A ∩ S) : ℝ)) := by
  let f (A : Finset α) := (∑ i ∈ A ∩ S, w i) - Real.log (traceCount F S (A ∩ S) : ℝ)
  have hpartition : (∑ A ∈ F, Real.exp (f A)) =
      ∑ B ∈ F.image (fun A => A ∩ S), Real.exp (∑ i ∈ B, w i) := by
    symm
    rw [← sum_fiberwise_of_maps_to (fun A hA => mem_image_of_mem (fun A => A ∩ S) hA)
      (fun A => Real.exp (f A))]
    refine sum_congr rfl fun B hB => ?_
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    rw [show (∑ B' ∈ F.filter (fun B' => B' ∩ S = A ∩ S), Real.exp (f B')) =
        ∑ _ ∈ F.filter (fun B' => B' ∩ S = A ∩ S),
          Real.exp (∑ i ∈ A ∩ S, w i) / traceCount F S (A ∩ S) from ?_]
    · rw [sum_const, nsmul_eq_mul]
      change _ = (traceCount F S (A ∩ S) : ℝ) * _
      field_simp [(traceCount_pos F S A hA).ne']
    · refine sum_congr rfl fun B' hB' => ?_
      simp only [f, (mem_filter.mp hB').2, Real.exp_sub,
        Real.exp_log (traceCount_pos F S A hA)]
  simpa only [f, hpartition] using entropy_le_log_sum_exp_sub_mean F hN q f hq hqsum

/-- A signed linear tilt on the trace, corrected by the logarithm of its fiber size. -/
theorem entropy_le_trace_tilt
    (F : Finset (Finset α)) (hN : F.Nonempty) (S : Finset α)
    (q : Finset α → ℝ) (hq : ∀ A ∈ F, 0 ≤ q A) (hqsum : ∑ A ∈ F, q A = 1)
    (w : α → ℝ) :
    entropy F q ≤ (∑ i ∈ S, Real.log (1 + Real.exp (w i))) -
      ∑ A ∈ F, q A * ((∑ i ∈ A ∩ S, w i) - Real.log (traceCount F S (A ∩ S) : ℝ)) := by
  have hcubepartition :
      (∑ B ∈ S.powerset, Real.exp (∑ i ∈ B, w i)) = ∏ i ∈ S, (1 + Real.exp (w i)) := by
    rw [show (∏ i ∈ S, (1 + Real.exp (w i))) = ∏ i ∈ S, (Real.exp (w i) + 1) from
      prod_congr rfl fun i _ => add_comm _ _,
      prod_add]
    simp [Real.exp_sum]
  have hupper : (∑ B ∈ F.image (fun A => A ∩ S), Real.exp (∑ i ∈ B, w i)) ≤
      ∏ i ∈ S, (1 + Real.exp (w i)) := by
    rw [← hcubepartition]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun B _ _ => (Real.exp_pos _).le)
    intro B hB
    obtain ⟨A, _, rfl⟩ := mem_image.mp hB
    exact mem_powerset.mpr inter_subset_right
  refine (entropy_le_realized_trace_tilt F hN S q hq hqsum w).trans ?_
  apply sub_le_sub_right
  rw [← Real.log_prod (fun i _ => (show 0 < 1 + Real.exp (w i) by positivity).ne')]
  exact Real.log_le_log (sum_pos (fun _ _ => Real.exp_pos _) (hN.image _)) hupper

private theorem sum_unionLaw (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∑ A ∈ F, unionLaw F A = 1 := by
  have hcard : 0 < (F.card : ℝ) := by exact_mod_cast hN.card_pos
  simpa [card_product, pow_two, div_self (mul_pos hcard hcard).ne'] using
    (sum_unionLaw_mul F hF (fun _ => 1))

private theorem mean_union_trace_tilt
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (S : Finset α) (w : α → ℝ) :
    (∑ A ∈ F, unionLaw F A * ∑ i ∈ A ∩ S, w i) =
      ∑ i ∈ S, w i * (2 * frequency F i - frequency F i ^ 2) := by
  have hcard : 0 < (F.card : ℝ) := by exact_mod_cast hN.card_pos
  calc
    _ = ∑ A ∈ F, ∑ i ∈ S, w i * (if i ∈ A then unionLaw F A else 0) := by
      refine sum_congr rfl fun A _ => ?_
      rw [mul_sum, show A ∩ S = S.filter (fun i => i ∈ A) by ext i; simp [and_comm],
        sum_filter]
      exact sum_congr rfl fun i _ => by by_cases hi : i ∈ A <;> simp [hi, mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, show (∑ A ∈ F, if i ∈ A then unionLaw F A else 0) =
          ∑ A ∈ F, unionLaw F A * (if i ∈ A then 1 else 0) from
        sum_congr rfl fun A _ => by by_cases hi : i ∈ A <;> simp [hi],
        sum_unionLaw_mul F hF, sum_union_mem, frequency]
      congr 1
      field_simp

/-- A trace certificate using only the union marginals and the expected log fiber size. -/
theorem gap_ge_trace_tilt
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (S : Finset α) (w : α → ℝ) :
    Real.log (F.card : ℝ) -
        (∑ A ∈ F, unionLaw F A * Real.log (traceCount F S (A ∩ S) : ℝ)) +
        (∑ i ∈ S, (w i * (2 * frequency F i - frequency F i ^ 2) -
          Real.log (1 + Real.exp (w i)))) ≤
      Real.log (F.card : ℝ) - entropy F (unionLaw F) := by
  have h := entropy_le_trace_tilt F hN S (unionLaw F)
    (fun A _ => by unfold unionLaw; positivity) (sum_unionLaw F hN hF) w
  simp_rw [mul_sub, sum_sub_distrib, mean_union_trace_tilt F hN hF] at h
  rw [sum_sub_distrib]
  linarith only [h]

/-- The exact trace support replaces the full Boolean cube in the log partition. -/
theorem gap_ge_realized_trace_tilt
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (S : Finset α) (w : α → ℝ) :
    Real.log (F.card : ℝ) -
        (∑ A ∈ F, unionLaw F A * Real.log (traceCount F S (A ∩ S) : ℝ)) +
        (∑ i ∈ S, w i * (2 * frequency F i - frequency F i ^ 2)) -
        Real.log (∑ B ∈ F.image (fun A => A ∩ S), Real.exp (∑ i ∈ B, w i)) ≤
      Real.log (F.card : ℝ) - entropy F (unionLaw F) := by
  have h := entropy_le_realized_trace_tilt F hN S (unionLaw F)
    (fun A _ => by unfold unionLaw; positivity) (sum_unionLaw F hN hF) w
  simp_rw [mul_sub, sum_sub_distrib, mean_union_trace_tilt F hN hF] at h
  linarith only [h]

/-- Normalize a trace tilt under the input law, including the actual fiber multiplicities. -/
theorem gap_ge_trace_moment
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (S : Finset α) (w : α → ℝ) :
    (∑ i ∈ S, w i * (2 * frequency F i - frequency F i ^ 2)) -
        Real.log ((∑ A ∈ F, Real.exp (∑ i ∈ A ∩ S, w i)) / (F.card : ℝ)) ≤
      Real.log (F.card : ℝ) - entropy F (unionLaw F) := by
  have hcard : 0 < (F.card : ℝ) := by exact_mod_cast hN.card_pos
  have h := entropy_le_log_sum_exp_sub_mean F hN (unionLaw F)
    (fun A => ∑ i ∈ A ∩ S, w i) (fun A _ => by unfold unionLaw; positivity)
    (sum_unionLaw F hN hF)
  rw [mean_union_trace_tilt F hN hF] at h
  have hexp : 0 < ∑ A ∈ F, Real.exp (∑ i ∈ A ∩ S, w i) :=
    sum_pos (fun _ _ => Real.exp_pos _) hN
  rw [Real.log_div hexp.ne' hcard.ne']
  linarith only [h]

/-- At frequencies at most one half, a product-moment cap gives a density-free trace gap. -/
theorem gap_ge_trace_of_product_moment
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (S : Finset α)
    (hp : ∀ i ∈ S, frequency F i ≤ 1 / 2) (K : ℝ)
    (hmoment : (∑ A ∈ F, Real.exp (∑ _ ∈ A ∩ S, Real.log (4 / 3))) / (F.card : ℝ) ≤
      K * ∏ i ∈ S, (1 + frequency F i / 3)) :
    (∑ i ∈ S, frequency F i) / 15 - Real.log K ≤
      Real.log (F.card : ℝ) - entropy F (unionLaw F) := by
  have ht : (4 / 15 : ℝ) ≤ Real.log (4 / 3) := by
    rw [show (4 / 3 : ℝ) = (10 / 9) * (6 / 5) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    have h₁ := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
    have h₂ := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 6 / 5 by norm_num)
    norm_num at h₁ h₂
    linarith only [h₁, h₂]
  have hp0 (i : α) : 0 ≤ frequency F i := by unfold frequency; positivity
  have hfactor (i : α) : 0 < 1 + frequency F i / 3 := by linarith [hp0 i]
  have hprod : 0 < ∏ i ∈ S, (1 + frequency F i / 3) :=
    prod_pos (fun i _ => hfactor i)
  have hcard : 0 < (F.card : ℝ) := by exact_mod_cast hN.card_pos
  have hmpos : 0 < (∑ A ∈ F, Real.exp (∑ _ ∈ A ∩ S, Real.log (4 / 3))) / (F.card : ℝ) :=
    div_pos (sum_pos (fun _ _ => Real.exp_pos _) hN) hcard
  have hK : 0 < K := pos_of_mul_pos_left (hmpos.trans_le hmoment) hprod.le
  have hlog := Real.log_le_log hmpos hmoment
  rw [Real.log_mul hK.ne' hprod.ne', Real.log_prod (fun i _ => (hfactor i).ne')] at hlog
  have hpoint (i : α) (hi : i ∈ S) :
      frequency F i / 15 ≤
        Real.log (4 / 3) * (2 * frequency F i - frequency F i ^ 2) -
          Real.log (1 + frequency F i / 3) := by
    have hq : (3 / 2 : ℝ) * frequency F i ≤ 2 * frequency F i - frequency F i ^ 2 := by
      nlinarith only [mul_nonneg (hp0 i) (sub_nonneg.mpr (hp i hi))]
    have hq0 : 0 ≤ 2 * frequency F i - frequency F i ^ 2 :=
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (hp0 i)).trans hq
    linarith only [mul_le_mul_of_nonneg_right ht hq0, hq,
      Real.log_le_sub_one_of_pos (hfactor i)]
  have hsum := sum_le_sum hpoint
  rw [← sum_div, sum_sub_distrib] at hsum
  have hgap := gap_ge_trace_moment F hN hF S (fun _ => Real.log (4 / 3))
  linarith only [hgap, hsum, hlog]

/-- A logarithmic gap without an injectivity or a trace-density hypothesis. -/
theorem normalized_gap_of_trace_product_moment
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (S : Finset α)
    (hp : ∀ i ∈ S, frequency F i ≤ 1 / 2) (K : ℝ)
    (hmoment : (∑ A ∈ F, Real.exp (∑ _ ∈ A ∩ S, Real.log (4 / 3))) / (F.card : ℝ) ≤
      K * ∏ i ∈ S, (1 + frequency F i / 3))
    (hmass : 3 / 5 * Real.log (F.card : ℝ) ≤ ∑ i ∈ S, frequency F i)
    (hslack : Real.log K ≤ Real.log (F.card : ℝ) / 500) :
    (19 / 500 : ℝ) * Real.log (F.card : ℝ) ≤
      Real.log (F.card : ℝ) - entropy F (unionLaw F) := by
  linarith only [gap_ge_trace_of_product_moment F hN hF S hp K hmoment, hmass, hslack]

/-- The maximum row contributes the full trace to the input moment. -/
theorem trace_moment_ge_top
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (S : Finset α) (hS : S ⊆ F.sup id) :
    (4 / 3 : ℝ) ^ S.card / (F.card : ℝ) ≤
      (∑ A ∈ F, Real.exp (∑ _ ∈ A ∩ S, Real.log (4 / 3))) / (F.card : ℝ) := by
  have htop : F.sup id ∈ F := by
    rw [← Finset.sup'_eq_sup hN id]
    exact Finset.sup'_induction hN id (p := (· ∈ F)) (fun A hA B hB => hF A hA B hB)
      (fun _ hA => hA)
  have hterm := Finset.single_le_sum
    (f := fun A => Real.exp (∑ _ ∈ A ∩ S, Real.log (4 / 3)))
    (fun _ _ => (Real.exp_pos _).le) htop
  rw [Finset.inter_eq_right.mpr hS, Finset.sum_const, nsmul_eq_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)] at hterm
  exact div_le_div_of_nonneg_right hterm (by positivity)

/-- Half-frequency marginals bound the independent input moment. -/
theorem trace_product_moment_le
    (F : Finset (Finset α)) (S : Finset α)
    (hp : ∀ i ∈ S, frequency F i ≤ 1 / 2) :
    (∏ i ∈ S, (1 + frequency F i / 3)) ≤ (7 / 6 : ℝ) ^ S.card := by
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod (fun i _ => ?_) (fun i hi => ?_)
  · unfold frequency
    positivity
  · linarith only [hp i hi]

/-- Any multiplicative cap on the trace moment has a size-dependent cost. -/
theorem log_trace_moment_excess_ge
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (S : Finset α) (hS : S ⊆ F.sup id)
    (hp : ∀ i ∈ S, frequency F i ≤ 1 / 2) (K : ℝ)
    (hmoment : (∑ A ∈ F, Real.exp (∑ _ ∈ A ∩ S, Real.log (4 / 3))) / (F.card : ℝ) ≤
      K * ∏ i ∈ S, (1 + frequency F i / 3)) :
    (S.card : ℝ) * Real.log (8 / 7) - Real.log (F.card : ℝ) ≤ Real.log K := by
  have hcard : 0 < (F.card : ℝ) := by exact_mod_cast hN.card_pos
  have hprod : 0 < ∏ i ∈ S, (1 + frequency F i / 3) := by
    refine Finset.prod_pos (fun i _ => ?_)
    unfold frequency
    positivity
  have hbase : (0 : ℝ) < (4 / 3) ^ S.card / (F.card : ℝ) := by positivity
  have hbound := (trace_moment_ge_top F hN hF S hS).trans hmoment
  have hK : 0 < K := pos_of_mul_pos_left (hbase.trans_le hbound) hprod.le
  have hlog := Real.log_le_log hbase hbound
  have hprodlog := Real.log_le_log hprod (trace_product_moment_le F S hp)
  rw [Real.log_div (by positivity) hcard.ne', Real.log_pow,
    Real.log_mul hK.ne' hprod.ne'] at hlog
  rw [Real.log_pow] at hprodlog
  rw [show (8 / 7 : ℝ) = (4 / 3) / (7 / 6) by norm_num,
    Real.log_div (by norm_num) (by norm_num), mul_sub]
  linarith only [hlog, hprodlog]

/-- The trace hypotheses for the normalized entropy gap constrain its size. -/
theorem trace_card_window
    (F : Finset (Finset α)) (hN : F.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (S : Finset α) (hS : S ⊆ F.sup id)
    (hp : ∀ i ∈ S, frequency F i ≤ 1 / 2) (K : ℝ)
    (hmoment : (∑ A ∈ F, Real.exp (∑ _ ∈ A ∩ S, Real.log (4 / 3))) / (F.card : ℝ) ≤
      K * ∏ i ∈ S, (1 + frequency F i / 3))
    (hmass : 3 / 5 * Real.log (F.card : ℝ) ≤ ∑ i ∈ S, frequency F i)
    (hslack : Real.log K ≤ Real.log (F.card : ℝ) / 500) :
    (6 / 5 : ℝ) * Real.log (F.card : ℝ) ≤ S.card ∧
      (S.card : ℝ) ≤ (501 / 500 : ℝ) * Real.log (F.card : ℝ) / Real.log (8 / 7) := by
  constructor
  · have hsum := Finset.sum_le_sum hp
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    linarith only [hsum, hmass]
  · have hpos : 0 < Real.log (8 / 7 : ℝ) := Real.log_pos (by norm_num)
    apply (le_div_iff₀ hpos).2
    linarith only [log_trace_moment_excess_ge F hN hF S hS hp K hmoment, hslack]

variable [Fintype α]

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
#print axioms Frankl.EntropyGap.gap_ge_trace_tilt
#print axioms Frankl.EntropyGap.gap_ge_realized_trace_tilt
#print axioms Frankl.EntropyGap.normalized_gap_of_trace_product_moment
