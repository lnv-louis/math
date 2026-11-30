import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# Trace-measurable certificates

The weighted Gibbs inequality bounds a trace-measurable certificate below by
the trace entropy plus the mean log fiber size. The fiber obstruction uses
the Chase–Lovett inequality on the trace as a hypothesis.
-/

namespace Frankl.TraceMeasurable

open Finset Real
open scoped goldenRatio

/-- The partition sum over traces pays the union-law mean log fiber size. -/
theorem weighted_gibbs {ι : Type*} (s : Finset ι) (C q f : ι → ℝ)
    (hC : ∀ i ∈ s, 0 < C i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hqsum : ∑ i ∈ s, q i = 1) :
    (∑ i ∈ s, q i * log (C i)) + (∑ i ∈ s, negMulLog (q i)) ≤
      log (∑ i ∈ s, C i * exp (f i)) - ∑ i ∈ s, q i * f i := by
  have hs : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hqsum
    exact zero_ne_one hqsum
  let Z := ∑ i ∈ s, C i * exp (f i)
  have hZ : 0 < Z := sum_pos (fun i hi => mul_pos (hC i hi) (exp_pos _)) hs
  have hterm (i : ι) (hi : i ∈ s) :
      q i * (log (C i) + f i - log Z - log (q i)) ≤ C i * exp (f i) / Z - q i := by
    have hnum := mul_pos (hC i hi) (exp_pos (f i))
    rcases eq_or_lt_of_le (hq i hi) with h0 | hp
    · simpa [← h0] using (div_nonneg hnum.le hZ.le)
    · have harg := div_pos hnum (mul_pos hZ hp)
      have hlog := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos harg) hp.le
      rw [log_div hnum.ne' (mul_pos hZ hp).ne', log_mul (hC i hi).ne' (exp_pos _).ne',
        log_exp, log_mul hZ.ne' hp.ne', sub_add_eq_sub_sub] at hlog
      have heq : q i * (C i * exp (f i) / (Z * q i) - 1) =
          C i * exp (f i) / Z - q i := by
        field_simp [hZ.ne', hp.ne']
      rwa [heq] at hlog
  have h := sum_le_sum hterm
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hqsum,
    one_mul, ← sum_div] at h
  change _ ≤ Z / Z - 1 at h
  rw [div_self hZ.ne', sub_self] at h
  simp only [negMulLog_eq_neg, sum_neg_distrib]
  linarith only [h]

/-- A certificate bounded below by trace entropy plus the union-law fiber term
can beat the Chase–Lovett baseline only when the union-law fibers are lighter. -/
theorem fiber_loophole {p logN HX HZ LX LZ cert : ℝ}
    (hinput : logN = HX + LX) (hCL : φ * (1 - p) * HX ≤ HZ)
    (hGibbs : HZ + LZ ≤ cert) (hcert : cert < φ * (1 - p) * logN) :
    LZ < φ * (1 - p) * LX := by
  rw [hinput, mul_add] at hcert
  linarith only [hCL, hGibbs, hcert]

end Frankl.TraceMeasurable
