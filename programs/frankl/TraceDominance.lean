import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Trace certificates are dominated by input subadditivity

For a trace `S`, the union side of the F4 certificate bounds `H(Z)` by
`L_Z + ∑ h(2pᵢ - pᵢ²)`, where `L_Z` is the union-law mean log fiber size.
The input side always gives `ln N ≤ L_X + ∑ h(pᵢ)`.
Assuming Boppana's inequality `φ y h(y) ≤ h(y²)`, the union side can only
improve on Chase–Lovett `φ(1-p) ln N ≤ H(Z)` when `L_Z < φ(1-p) L_X`.
In particular constant-fiber traces, including injective traces, never help.
-/

namespace Frankl

open Real Finset
open scoped goldenRatio

/-- Boppana's inequality for the natural-log binary entropy. -/
def Boppana : Prop :=
  ∀ y : ℝ, 0 ≤ y → y ≤ 1 → φ * y * binEntropy y ≤ binEntropy (y ^ 2)

theorem union_coord_ge (hB : Boppana) {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxp : x ≤ p) :
    φ * (1 - p) * binEntropy x ≤ binEntropy (2 * x - x ^ 2) := by
  have h1 := hB (1 - x) (by linarith) (by linarith)
  have hsq : 2 * x - x ^ 2 = 1 - (1 - x) ^ 2 := by ring
  rw [binEntropy_one_sub] at h1
  rw [hsq, binEntropy_one_sub]
  have hh := binEntropy_nonneg hx0 hx1
  have hφ := goldenRatio_pos
  nlinarith [mul_nonneg hφ.le hh]

theorem union_sum_ge {ι : Type*} (hB : Boppana) (S : Finset ι) (q : ι → ℝ) {p : ℝ}
    (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ 1 ∧ q i ≤ p) :
    φ * (1 - p) * ∑ i ∈ S, binEntropy (q i) ≤ ∑ i ∈ S, binEntropy (2 * q i - q i ^ 2) := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => union_coord_ge hB (hq i hi).1 (hq i hi).2.1 (hq i hi).2.2

/-- A trace certificate refutes Chase–Lovett only when union fibers are lighter. -/
theorem fiber_loophole {ι : Type*} (hB : Boppana) (S : Finset ι) (q : ι → ℝ)
    {p logN LX LZ : ℝ} (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ 1 ∧ q i ≤ p) (hp : p ≤ 1)
    (hinput : logN ≤ LX + ∑ i ∈ S, binEntropy (q i))
    (hcert : LZ + ∑ i ∈ S, binEntropy (2 * q i - q i ^ 2) < φ * (1 - p) * logN) :
    LZ < φ * (1 - p) * LX := by
  have hs := union_sum_ge hB S q hq
  have hc : 0 ≤ φ * (1 - p) := mul_nonneg goldenRatio_pos.le (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hinput hc]

/-- Constant-fiber traces never refute Chase–Lovett once `p ≥ 1 - 1/φ`. -/
theorem constant_fiber_dominated {ι : Type*} (hB : Boppana) (S : Finset ι) (q : ι → ℝ)
    {p logN L : ℝ} (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ 1 ∧ q i ≤ p) (hp : p ≤ 1)
    (hpφ : φ * (1 - p) ≤ 1) (hL : 0 ≤ L)
    (hinput : logN ≤ L + ∑ i ∈ S, binEntropy (q i)) :
    φ * (1 - p) * logN ≤ L + ∑ i ∈ S, binEntropy (2 * q i - q i ^ 2) := by
  by_contra h
  have := fiber_loophole hB S q hq hp hinput (lt_of_not_ge h)
  nlinarith

end Frankl
