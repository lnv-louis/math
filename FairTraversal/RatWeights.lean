module

public import FairTraversal.Defs

/-!
# Rational convex combinations

A rational point in the real convex hull of finitely many rational points is a rational convex
combination of them. This is the step "since `y` is rational it is a rational convex combination"
in the proof of Proposition 2.3 of the paper.

Proof: by Carathéodory's theorem the point is a positive real combination of affinely independent
points of the family. A `ℚ`-linear retraction `ℝ → ℚ` of the inclusion sends the real weights to
rational weights satisfying the same (rational) linear equations; by affine independence these
are the original weights, hence positive.
-/

@[expose] public section

namespace FairTraversal

/-- If the rational vector `y` is a real convex combination of the rational vectors `x k`, it is a
rational convex combination of them. -/
theorem exists_rat_weights_of_mem_convexHull {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : κ → ι → ℚ) (y : ι → ℚ)
    (h : (fun i => (y i : ℝ)) ∈ convexHull ℝ (Set.range fun k => fun i => (x k i : ℝ))) :
    ∃ w : κ → ℚ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ ∀ i, ∑ k, w k * x k i = y i := by
  classical
  obtain ⟨J, _, z, lam, hz, hind, hpos, hsum, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull h
  choose k hk using fun j => hz (Set.mem_range_self j)
  -- a ℚ-linear retraction of the inclusion ℚ → ℝ
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  have hπq : ∀ q : ℚ, π (q : ℝ) = q := fun q => by
    have := LinearMap.congr_fun hπ q
    simpa using this
  have hπmul : ∀ (q : ℚ) (r : ℝ), π (r * (q : ℝ)) = π r * q := fun q r => by
    have : r * (q : ℝ) = q • r := by rw [Rat.smul_def, mul_comm]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  let μ : J → ℚ := fun j => π (lam j)
  have hμsum : ∑ j, μ j = 1 := by
    have := congrArg π hsum
    rw [map_sum] at this
    rw [this]
    simpa using hπq 1
  have hμcomb : ∀ i, ∑ j, μ j * x (k j) i = y i := by
    intro i
    have h1 := congrFun hcomb i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∑ j, lam j * (x (k j) i : ℝ) = (y i : ℝ) := by
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by rw [← hk j]
    have h3 := congrArg π h2
    rw [map_sum, hπq] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun j _ => (hπmul _ _).symm
  -- by affine independence the rational weights are the real ones
  have hμeq : ∀ j, (μ j : ℝ) = lam j := by
    have hw0 : ∑ j, (lam j - (μ j : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]
      have : ((∑ j, μ j : ℚ) : ℝ) = 1 := by rw [hμsum]; norm_num
      push_cast at this
      rw [this, sub_self]
    have hw1 : ∑ j, (lam j - (μ j : ℝ)) • z j = 0 := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul]
      rw [Finset.sum_sub_distrib]
      have h1 := congrFun hcomb i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [h1]
      have h2 : ∑ j, (μ j : ℝ) * z j i = (y i : ℝ) := by
        rw [← hμcomb i]
        push_cast
        exact Finset.sum_congr rfl fun j _ => by rw [← hk j]
      rw [h2, sub_self]
    intro j
    have := (affineIndependent_iff.mp hind) Finset.univ _ hw0 hw1 j (Finset.mem_univ j)
    linarith
  have hμpos : ∀ j, 0 < μ j := fun j => by
    have : (0 : ℝ) < (μ j : ℝ) := by rw [hμeq j]; exact hpos j
    exact_mod_cast this
  refine ⟨fun c => ∑ j, if k j = c then μ j else 0, fun c => ?_, ?_, fun i => ?_⟩
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact (hμpos j).le; exact le_rfl]
  · rw [Finset.sum_comm]
    simpa using hμsum
  · rw [← hμcomb i]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simp
