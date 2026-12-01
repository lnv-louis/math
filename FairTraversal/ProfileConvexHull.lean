module

public import FairTraversal.Defs

/-!
# Prefix-saturating profiles certify a finite profile convex hull

Ported from `programs/gillibert/ProfileConvexHull.lean` of the `lnv-louis/math` repository.
This is the summation-by-parts argument in the proof of Proposition 2.3 of the paper.
-/

@[expose] public section

open scoped BigOperators

namespace FairTraversal

private theorem weightedPrefixLe {ι : Type*} (d w : ι → ℝ) (l : List ι) (b : ℝ)
    (hs : l.Pairwise fun i j => w j ≤ w i) (hb : ∀ i ∈ l, b ≤ w i)
    (hp : ∀ t : List ι, t <+: l → 0 ≤ (t.map d).sum) :
    b * (l.map d).sum ≤ (l.map fun i => w i * d i).sum := by
  induction l using List.reverseRecOn generalizing b with
  | nil => simp
  | append_singleton l a ih =>
    have hl : l <+: l ++ [a] := ⟨[a], rfl⟩
    have hpair := List.pairwise_append.mp hs
    have hprev := ih (w a) hpair.1
      (fun i hi => hpair.2.2 i hi a (List.mem_singleton_self a))
      (fun t ht => hp t (ht.trans hl))
    calc
      b * ((l ++ [a]).map d).sum ≤ w a * ((l ++ [a]).map d).sum :=
        mul_le_mul_of_nonneg_right (hb a (by simp)) (hp _ List.prefix_rfl)
      _ ≤ ((l ++ [a]).map fun i => w i * d i).sum := by
        simp only [List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, mul_add]
        exact add_le_add_left hprev _

private theorem sum_toFinset_eq_list {ι : Type*} [DecidableEq ι] (f : ι → ℝ)
    {l : List ι} (hl : l.Nodup) : ∑ i ∈ l.toFinset, f i = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), ih hl.2]
    rfl

private theorem apply_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →L[ℝ] ℝ) (z : ι → ℝ) :
    f z = ∑ i, f (Pi.single i 1) * z i := by
  conv_lhs => rw [pi_eq_sum_univ' z]
  simp [mul_comm]

/-- With a witness saturating all prefix bounds for each ordering, the
nonnegative vectors satisfying the rank bounds and total sum are exactly
the convex hull of the profiles. -/
theorem convexHull_eq_prefixPolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Set (ι → ℝ)) (hP : P.Finite) (rank : Finset ι → ℝ) (total : ℝ)
    (hbound : ∀ z ∈ P, (∀ i, 0 ≤ z i) ∧ (∑ i, z i) = total ∧
      ∀ T : Finset ι, (∑ i ∈ T, z i) ≤ rank T)
    (hprefix : ∀ l : List ι, l.Nodup → l.toFinset = Finset.univ →
      ∃ z ∈ P, ∀ t : List ι, t <+: l → (∑ i ∈ t.toFinset, z i) = rank t.toFinset) :
    convexHull ℝ P = {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = total ∧
      ∀ T : Finset ι, (∑ i ∈ T, x i) ≤ rank T} := by
  apply Set.Subset.antisymm
  · refine convexHull_min hbound (convex_iff_add_mem.mpr ?_)
    intro x hx y hy a b ha hb hab
    obtain ⟨hx₀, hx₁, hx₂⟩ := hx
    obtain ⟨hy₀, hy₁, hy₂⟩ := hy
    change (∀ i, 0 ≤ a * x i + b * y i) ∧ (∑ i, (a * x i + b * y i)) = total ∧
      ∀ T : Finset ι, (∑ i ∈ T, (a * x i + b * y i)) ≤ rank T
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx₀ i)) (mul_nonneg hb (hy₀ i)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx₁, hy₁,
        ← add_mul, hab, one_mul]
    · intro T
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc
        _ ≤ a * rank T + b * rank T :=
          add_le_add (mul_le_mul_of_nonneg_left (hx₂ T) ha)
            (mul_le_mul_of_nonneg_left (hy₂ T) hb)
        _ = _ := by rw [← add_mul, hab, one_mul]
  · intro x hx
    obtain ⟨_, hxsum, hxrank⟩ := hx
    by_contra hout
    obtain ⟨f, c, hc, hcx⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ P) (hP.isClosed_convexHull ℝ) hout
    let w : ι → ℝ := fun i => f (Pi.single i 1)
    let l := Finset.univ.toList.mergeSort (fun i j => decide (w j ≤ w i))
    have hperm := List.mergeSort_perm Finset.univ.toList (fun i j => decide (w j ≤ w i))
    have hn : l.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
    have hfull : l.toFinset = Finset.univ := by
      ext i
      rw [List.mem_toFinset, hperm.mem_iff]
      simp
    have hsorted : l.Pairwise (fun i j => w j ≤ w i) := by
      simpa only [decide_eq_true_eq] using
        (List.pairwise_mergeSort (l := Finset.univ.toList)
          (le := fun i j => decide (w j ≤ w i))
          (by simpa only [decide_eq_true_eq] using fun _ _ _ h₁ h₂ => h₂.trans h₁)
          (by simpa only [Bool.or_eq_true_iff, decide_eq_true_eq] using
            fun i j => le_total (w j) (w i)))
    obtain ⟨y, hy, hyeq⟩ := hprefix l hn hfull
    let d : ι → ℝ := fun i => y i - x i
    have hnonneg (t : List ι) (ht : t <+: l) : 0 ≤ (t.map d).sum := by
      rw [← sum_toFinset_eq_list d (hn.sublist ht.sublist)]
      change 0 ≤ ∑ i ∈ t.toFinset, (y i - x i)
      rw [Finset.sum_sub_distrib, hyeq t ht]
      exact sub_nonneg.mpr (hxrank _)
    have htotal : (l.map d).sum = 0 := by
      rw [← sum_toFinset_eq_list d hn, hfull]
      change (∑ i, (y i - x i)) = 0
      rw [Finset.sum_sub_distrib, (hbound y hy).2.1, hxsum, sub_self]
    obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ i, b ≤ w i := by
      obtain ⟨b, hb⟩ := (Set.finite_range w).bddBelow
      exact ⟨b, fun i => hb (Set.mem_range_self i)⟩
    have hobj := weightedPrefixLe d w l b hsorted (fun i _ => hb i) hnonneg
    rw [htotal, mul_zero, ← sum_toFinset_eq_list (fun i => w i * d i) hn, hfull] at hobj
    change 0 ≤ ∑ i, w i * (y i - x i) at hobj
    simp only [mul_sub, Finset.sum_sub_distrib] at hobj
    have hge : f x ≤ f y := by
      rw [apply_eq_sum_single f x, apply_eq_sum_single f y]
      exact sub_nonneg.mp hobj
    exact (not_lt_of_ge hge) ((hc y (subset_convexHull ℝ P hy)).trans hcx)


end FairTraversal
