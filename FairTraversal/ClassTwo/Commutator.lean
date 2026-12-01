module

public import FairTraversal.Paths

/-!
# Commutator calculus in class at most two

Elementary identities in a group with `commutator G ≤ center G`. Mathlib's convention is
`⁅a, b⁆ = a * b * a⁻¹ * b⁻¹`, so `c * h * c⁻¹ = ⁅c, h⁆ * h`; the paper's map `B` of Section 3.1 is
`h ↦ ⁅c, h⁆` read modulo `⁅K, K⁆ ⊓ H`.
-/

@[expose] public section

namespace FairTraversal

open scoped commutatorElement

variable {G : Type*} [Group G]

theorem commutatorElement_mem_center (hclass : commutator G ≤ Subgroup.center G) (a b : G) :
    ⁅a, b⁆ ∈ Subgroup.center G :=
  hclass (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

/-- In class two the commutator is multiplicative in the second argument. -/
theorem commutatorElement_mul_right (hclass : commutator G ≤ Subgroup.center G) (a b c : G) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  have hz := Subgroup.mem_center_iff.mp (commutatorElement_mem_center hclass a c)
  calc ⁅a, b * c⁆ = a * b * a⁻¹ * (⁅a, c⁆ * b⁻¹) := by
        simp only [commutatorElement_def]; group
    _ = a * b * a⁻¹ * (b⁻¹ * ⁅a, c⁆) := by rw [hz b⁻¹]
    _ = ⁅a, b⁆ * ⁅a, c⁆ := by simp only [commutatorElement_def]; group

/-- In class two the commutator is multiplicative in the first argument. -/
theorem commutatorElement_mul_left (hclass : commutator G ≤ Subgroup.center G) (a b c : G) :
    ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  have hz := Subgroup.mem_center_iff.mp (commutatorElement_mem_center hclass b c)
  calc ⁅a * b, c⁆ = a * ⁅b, c⁆ * (c * a⁻¹ * c⁻¹) := by
        simp only [commutatorElement_def]; group
    _ = ⁅b, c⁆ * a * (c * a⁻¹ * c⁻¹) := by rw [hz a]
    _ = ⁅b, c⁆ * ⁅a, c⁆ := by simp only [commutatorElement_def]; group
    _ = ⁅a, c⁆ * ⁅b, c⁆ := (hz _).symm

/-- The two transitions `δ * c` and `δ⁻¹ * c⁻¹` of the signed lift commute:
`δ⁻¹ * c⁻¹ = (δ * c)⁻¹ * ⁅c, δ⁆⁻¹` with `⁅c, δ⁆` central. -/
theorem commute_transitions (hclass : commutator G ≤ Subgroup.center G) (δ c : G) :
    Commute (δ * c) (δ⁻¹ * c⁻¹) := by
  have hz := Subgroup.mem_center_iff.mp (commutatorElement_mem_center hclass δ c)
  have h1 : δ⁻¹ * c⁻¹ * (δ * c) = δ⁻¹ * c⁻¹ * ⁅δ, c⁆ * (c * δ) := by
    simp only [commutatorElement_def]; group
  change δ * c * (δ⁻¹ * c⁻¹) = δ⁻¹ * c⁻¹ * (δ * c)
  rw [h1, hz (δ⁻¹ * c⁻¹)]
  simp only [commutatorElement_def]; group

theorem transition_neg_eq (hclass : commutator G ≤ Subgroup.center G) (δ c : G) :
    δ⁻¹ * c⁻¹ = (δ * c)⁻¹ * ⁅c, δ⁆⁻¹ := by
  -- a group identity; `hclass` is not needed
  have _ := hclass
  simp only [commutatorElement_def]; group

/-- In class two, `(a * b) ^ k` and `a ^ k * b ^ k` differ by an element of the commutator
subgroup of any subgroup containing `a` and `b`. -/
theorem mul_pow_mem_commutator (hclass : commutator G ≤ Subgroup.center G) (K : Subgroup G)
    {a b : G} (ha : a ∈ K) (hb : b ∈ K) (k : ℕ) :
    (a * b) ^ k * (a ^ k * b ^ k)⁻¹ ∈ ⁅K, K⁆ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have key : (a * b) ^ (k + 1) * (a ^ (k + 1) * b ^ (k + 1))⁻¹ =
        (a * b) ^ k * (a ^ k * b ^ k)⁻¹ * ⁅b ^ k, a⁆ := by
      have hz := Subgroup.mem_center_iff.mp (commutatorElement_mem_center hclass (b ^ k) a)
      rw [pow_succ, pow_succ, pow_succ]
      generalize a ^ k = A at *
      generalize b ^ k = B at *
      generalize (a * b) ^ k = C
      have h2 : (A * B)⁻¹ * ⁅B, a⁆ = B⁻¹ * ⁅B, a⁆ * A⁻¹ := by
        rw [mul_inv_rev, mul_assoc, hz A⁻¹, mul_assoc]
      rw [mul_assoc C (A * B)⁻¹, h2]
      simp only [commutatorElement_def]; group
    rw [key]
    exact mul_mem ih (Subgroup.commutator_mem_commutator (pow_mem hb k) ha)

private theorem commutatorElement_inv_left' (hclass : commutator G ≤ Subgroup.center G)
    (x y : G) : ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← commutatorElement_mul_left hclass, inv_mul_cancel,
    commutatorElement_one_left]

/-- For fixed `y`, the set of `x` with `⁅x, y⁆ ∈ R` is closed under the group operations. -/
private theorem commutatorElement_mem_of_mem_closure (hclass : commutator G ≤ Subgroup.center G)
    {S : Set G} {R : Subgroup G} {y : G} (hS : ∀ s ∈ S, ⁅s, y⁆ ∈ R) {x : G}
    (hx : x ∈ Subgroup.closure S) : ⁅x, y⁆ ∈ R := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => rw [commutatorElement_one_left]; exact one_mem R
  | mul x x' _ _ ihx ihx' => rw [commutatorElement_mul_left hclass]; exact mul_mem ihx ihx'
  | inv x _ ih => rw [commutatorElement_inv_left' hclass]; exact inv_mem ih

private theorem commutatorElement_mem_of_mem_sup_left (hclass : commutator G ≤ Subgroup.center G)
    {A B R : Subgroup G} {y : G} (hA : ∀ a ∈ A, ⁅a, y⁆ ∈ R) (hB : ∀ b ∈ B, ⁅b, y⁆ ∈ R) {x : G}
    (hx : x ∈ A ⊔ B) : ⁅x, y⁆ ∈ R := by
  rw [Subgroup.sup_eq_closure] at hx
  refine commutatorElement_mem_of_mem_closure hclass (fun s hs => ?_) hx
  rcases hs with hs | hs
  exacts [hA s hs, hB s hs]

private theorem commutatorElement_mem_of_mem_sup (hclass : commutator G ≤ Subgroup.center G)
    {A B R : Subgroup G} (hAA : ∀ a ∈ A, ∀ a' ∈ A, ⁅a, a'⁆ ∈ R)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ R) (hBB : ∀ b ∈ B, ∀ b' ∈ B, ⁅b, b'⁆ ∈ R) {x y : G}
    (hx : x ∈ A ⊔ B) (hy : y ∈ A ⊔ B) : ⁅x, y⁆ ∈ R := by
  have hBA : ∀ b ∈ B, ∀ a ∈ A, ⁅b, a⁆ ∈ R := fun b hb a ha => by
    rw [← commutatorElement_inv]; exact inv_mem (hAB a ha b hb)
  refine commutatorElement_mem_of_mem_sup_left hclass (fun a ha => ?_) (fun b hb => ?_) hx
  · rw [← commutatorElement_inv]
    exact inv_mem (commutatorElement_mem_of_mem_sup_left hclass (fun a' ha' => hAA a' ha' a ha)
      (fun b hb => hBA b hb a ha) hy)
  · rw [← commutatorElement_inv]
    exact inv_mem (commutatorElement_mem_of_mem_sup_left hclass (fun a ha => hAB a ha b hb)
      (fun b' hb' => hBB b' hb' b hb) hy)

/-- The commutator subgroup of `⟨H, c⟩` is generated by `⁅H, H⁆` and the commutators `⁅c, h⁆`,
`h ∈ H` (paper, Section 3.1: `B` is onto). -/
theorem commutator_sup_zpowers_le (hclass : commutator G ≤ Subgroup.center G) (H : Subgroup G)
    (c : G) :
    ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ ≤
      ⁅H, H⁆ ⊔ Subgroup.closure ((fun h => ⁅c, h⁆) '' (H : Set G)) := by
  refine Subgroup.commutator_le.mpr fun x hx y hy =>
    commutatorElement_mem_of_mem_sup hclass (fun a ha a' ha' => ?_) (fun a ha b hb => ?_)
      (fun b hb b' hb' => ?_) hx hy
  · exact Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator ha ha')
  · rw [← commutatorElement_inv]
    refine inv_mem ?_
    rw [Subgroup.zpowers_eq_closure] at hb
    refine commutatorElement_mem_of_mem_closure hclass (fun s hs => ?_) hb
    rw [Set.mem_singleton_iff.mp hs]
    exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨a, ha, rfl⟩)
  · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb'
    rw [commutatorElement_eq_one_iff_commute.mpr ((Commute.refl c).zpow_zpow m n)]
    exact one_mem _

/-- If `c ∈ H * ⁅K, K⁆` with `K = ⟨H, c⟩`, then `c ∈ H` (paper, Section 3.1: `q > 1`). -/
theorem mem_of_mem_sup_commutator (hclass : commutator G ≤ Subgroup.center G) (H : Subgroup G)
    (c : G) (h : c ∈ H ⊔ ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆) : c ∈ H := by
  have hK : H ⊔ Subgroup.zpowers c ≤
      H ⊔ ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ :=
    sup_le le_sup_left ((Subgroup.zpowers_le).mpr h)
  have hcen : ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ ≤ Subgroup.center G :=
    (Subgroup.commutator_mono le_top le_top).trans hclass
  have hone : ∀ a : G, ∀ b ∈ ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆, ⁅a, b⁆ = 1 :=
    fun a b hb => commutatorElement_eq_one_iff_commute.mpr
      (Subgroup.mem_center_iff.mp (hcen hb) a)
  have hK'H : ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ ≤ ⁅H, H⁆ :=
    Subgroup.commutator_le.mpr fun x hx y hy =>
      commutatorElement_mem_of_mem_sup hclass
        (fun a ha a' ha' => Subgroup.commutator_mem_commutator ha ha')
        (fun a _ b hb => by rw [hone a b hb]; exact one_mem _)
        (fun b _ b' hb' => by rw [hone b b' hb']; exact one_mem _) (hK hx) (hK hy)
  have hHH : ⁅H, H⁆ ≤ H := Subgroup.commutator_le.mpr fun x hx y hy => by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  exact (sup_le le_rfl (hK'H.trans hHH)) h

end FairTraversal
