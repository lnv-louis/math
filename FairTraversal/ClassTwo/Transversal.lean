module

public import FairTraversal.ClassTwo.Commutator

/-!
# The transitions generate a transversal subgroup

Let `K = ⟨H, c⟩` have class at most two and let `δ ∈ H` be such that `⁅c, δ⁆` generates
`⁅K, K⁆` modulo `H` (in the paper: `u = B(δ)` generates the relative defect `W`). Then the abelian
subgroup `M = ⟨δ * c, δ⁻¹ * c⁻¹⟩` satisfies `M * H = K`, so `[M : M ⊓ H] = [K : H]`: this replaces
the coordinates `(i, f)` on `𝒦` in the proof of Lemma 3.3. The order of `δ * c` modulo `H` is
divisible by `p`.
-/

@[expose] public section

namespace FairTraversal

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- If `M ≤ K`, `H ≤ K` and `K ⊆ M * H`, then `[M : M ⊓ H] = [K : H]`. -/
theorem relIndex_eq_of_forall_exists_mul [Finite G] {H M K : Subgroup G} (hM : M ≤ K) (hH : H ≤ K)
    (h : ∀ k ∈ K, ∃ a ∈ M, a⁻¹ * k ∈ H) : H.relIndex M = H.relIndex K := by
  rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card]
  refine Nat.card_eq_of_bijective (Subgroup.quotientSubgroupOfEmbeddingOfLE H hM)
    ⟨(Subgroup.quotientSubgroupOfEmbeddingOfLE H hM).injective, fun q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H k =>
    obtain ⟨a, ha, hak⟩ := h k k.2
    refine ⟨QuotientGroup.mk ⟨a, ha⟩, ?_⟩
    rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq]
    exact hak

/-- In class two, inverting both arguments does not change the commutator. -/
private theorem commutatorElement_inv_inv (hclass : commutator G ≤ Subgroup.center G) (a b : G) :
    ⁅a⁻¹, b⁻¹⁆ = ⁅a, b⁆ := by
  have h1 : ⁅a⁻¹, b⁻¹⁆ * ⁅a, b⁻¹⁆ = 1 := by
    rw [← commutatorElement_mul_left hclass, inv_mul_cancel, commutatorElement_one_left]
  have h2 : ⁅a, b⁆ * ⁅a, b⁻¹⁆ = 1 := by
    rw [← commutatorElement_mul_right hclass, mul_inv_cancel, commutatorElement_one_right]
  exact mul_right_cancel (h1.trans h2.symm)

private theorem transition_step_alg (δ c h u z h₁ : G) (hu : ∀ g, g * u = u * g)
    (hz : ∀ g, g * z = z * g) (hu1 : u * (δ * c * δ⁻¹ * c⁻¹) = 1)
    (hw : h⁻¹ * c⁻¹ * h * c = h₁ * z) : h * c = δ * c * (u * z) * (δ⁻¹ * h * h₁) := by
  have e : δ * c * (u * z) * (δ⁻¹ * h * h₁) = u * (δ * c * δ⁻¹ * c⁻¹) * (h * c) :=
    calc δ * c * (u * z) * (δ⁻¹ * h * h₁) = δ * c * u * (z * (δ⁻¹ * h * h₁)) := by group
      _ = u * (δ * c) * (δ⁻¹ * h * h₁ * z) := by rw [hu (δ * c), hz]
      _ = u * (δ * c) * (δ⁻¹ * h * (h₁ * z)) := by group
      _ = u * (δ * c) * (δ⁻¹ * h * (h⁻¹ * c⁻¹ * h * c)) := by rw [hw]
      _ = u * (δ * c * δ⁻¹ * c⁻¹) * (h * c) := by group
  rw [e, hu1, one_mul]

/-- One step of the induction for `exists_transition_mul_of_mem`: the set `M * H` is stable under
right multiplication by `c`. -/
private theorem transition_step (H M : Subgroup G) {δ c u : G} (hδ : δ ∈ H) (hδc : δ * c ∈ M)
    (huM : u ∈ M) (huc : u ∈ Subgroup.center G) (hu1 : u * (δ * c * δ⁻¹ * c⁻¹) = 1)
    (hL : ∀ h ∈ H, h⁻¹ * c⁻¹ * h * c ∈ H ⊔ Subgroup.zpowers u) {k : G}
    (hk : ∃ a ∈ M, a⁻¹ * k ∈ H) : ∃ a ∈ M, a⁻¹ * (k * c) ∈ H := by
  obtain ⟨a, ha, hak⟩ := hk
  have hzle : Subgroup.zpowers u ≤ Subgroup.center G := (Subgroup.zpowers_le).mpr huc
  haveI : (Subgroup.zpowers u).Normal := Subgroup.normal_of_le_center hzle
  obtain ⟨h₁, hh₁, z, hz, hw⟩ := Subgroup.mem_sup_of_normal_right.mp (hL _ hak)
  have key := transition_step_alg δ c (a⁻¹ * k) u z h₁
    (fun g => Subgroup.mem_center_iff.mp huc g) (fun g => Subgroup.mem_center_iff.mp (hzle hz) g)
    hu1 hw.symm
  refine ⟨a * (δ * c) * (u * z), mul_mem (mul_mem ha hδc)
    (mul_mem huM ((Subgroup.zpowers_le.mpr huM) hz)), ?_⟩
  have e : (a * (δ * c) * (u * z))⁻¹ * (k * c) = δ⁻¹ * (a⁻¹ * k) * h₁ := by
    have e1 : k * c = a * (a⁻¹ * k * c) := by group
    rw [e1, key]
    group
  rw [e]
  exact mul_mem (mul_mem (inv_mem hδ) hak) hh₁

/-- `K = M * H` for `M = ⟨δ * c, δ⁻¹ * c⁻¹⟩`. -/
theorem exists_transition_mul_of_mem (hclass : commutator G ≤ Subgroup.center G) (H : Subgroup G)
    {c δ : G} (hδ : δ ∈ H)
    (hgen : ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ ≤ H ⊔ Subgroup.zpowers ⁅c, δ⁆)
    {k : G} (hk : k ∈ H ⊔ Subgroup.zpowers c) :
    ∃ a ∈ Subgroup.closure {δ * c, δ⁻¹ * c⁻¹}, a⁻¹ * k ∈ H := by
  have hcK : c ∈ H ⊔ Subgroup.zpowers c :=
    (le_sup_right : Subgroup.zpowers c ≤ _) (Subgroup.mem_zpowers c)
  have hHK : H ≤ H ⊔ Subgroup.zpowers c := le_sup_left
  have h1M : δ * c ∈ Subgroup.closure {δ * c, δ⁻¹ * c⁻¹} := Subgroup.subset_closure (by simp)
  have h2M : δ⁻¹ * c⁻¹ ∈ Subgroup.closure {δ * c, δ⁻¹ * c⁻¹} := Subgroup.subset_closure (by simp)
  have huM : ⁅c, δ⁆ ∈ Subgroup.closure {δ * c, δ⁻¹ * c⁻¹} := by
    have e : ⁅c, δ⁆ = (δ * c * (δ⁻¹ * c⁻¹))⁻¹ := by
      rw [commutatorElement_def]
      group
    rw [e]
    exact inv_mem (mul_mem h1M h2M)
  have huc := commutatorElement_mem_center hclass c δ
  have hL : ∀ x ∈ H ⊔ Subgroup.zpowers c, ∀ h ∈ H,
      h⁻¹ * x⁻¹ * h * x ∈ H ⊔ Subgroup.zpowers ⁅c, δ⁆ := fun x hx h hh => by
    have e : h⁻¹ * x⁻¹ * h * x = ⁅h⁻¹, x⁻¹⁆ := by
      rw [commutatorElement_def, inv_inv, inv_inv]
    rw [e]
    exact hgen (Subgroup.commutator_mem_commutator (inv_mem (hHK hh)) (inv_mem hx))
  have hK : H ⊔ Subgroup.zpowers c = Subgroup.closure ((H : Set G) ∪ {c}) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.zpowers_eq_closure]
  rw [hK] at hk
  induction hk using Subgroup.closure_induction_right with
  | one => exact ⟨1, one_mem _, by simp⟩
  | mul_right x hx y hy ih =>
    rcases hy with hy | hy
    · obtain ⟨a, ha, hax⟩ := ih
      exact ⟨a, ha, by rw [← mul_assoc]; exact mul_mem hax hy⟩
    · rw [Set.mem_singleton_iff.mp hy]
      refine transition_step H _ hδ h1M huM huc ?_ (hL c hcK) ih
      rw [commutatorElement_def]
      group
  | mul_inv_cancel x hx y hy ih =>
    rcases hy with hy | hy
    · obtain ⟨a, ha, hax⟩ := ih
      exact ⟨a, ha, by rw [← mul_assoc]; exact mul_mem hax (inv_mem hy)⟩
    · rw [Set.mem_singleton_iff.mp hy]
      refine transition_step H _ (inv_mem hδ) h2M huM huc ?_ (hL c⁻¹ (inv_mem hcK)) ih
      have e : δ⁻¹ * c⁻¹ * δ⁻¹⁻¹ * c⁻¹⁻¹ = ⁅δ⁻¹, c⁻¹⁆ := rfl
      rw [e, commutatorElement_inv_inv hclass, ← commutatorElement_inv c δ, mul_inv_cancel]

/-- `[⟨δ * c, δ⁻¹ * c⁻¹⟩ : ⟨δ * c, δ⁻¹ * c⁻¹⟩ ⊓ H] = [⟨H, c⟩ : H]`. -/
theorem relIndex_closure_transitions [Finite G] (hclass : commutator G ≤ Subgroup.center G)
    (H : Subgroup G) {c δ : G} (hδ : δ ∈ H)
    (hgen : ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ ≤ H ⊔ Subgroup.zpowers ⁅c, δ⁆) :
    H.relIndex (Subgroup.closure {δ * c, δ⁻¹ * c⁻¹}) = H.relIndex (H ⊔ Subgroup.zpowers c) := by
  have hcK : c ∈ H ⊔ Subgroup.zpowers c :=
    (le_sup_right : Subgroup.zpowers c ≤ _) (Subgroup.mem_zpowers c)
  have hδK : δ ∈ H ⊔ Subgroup.zpowers c := (le_sup_left : H ≤ _) hδ
  refine relIndex_eq_of_forall_exists_mul ?_ le_sup_left
    fun k hk => exists_transition_mul_of_mem hclass H hδ hgen hk
  rw [Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact Subgroup.mul_mem _ hδK hcK
  · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hδK) (Subgroup.inv_mem _ hcK)

/-- The index of a subgroup of a finite `p`-group in a larger subgroup is a power of `p`. -/
theorem exists_relIndex_eq_prime_pow [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (H K : Subgroup G) : ∃ n : ℕ, H.relIndex K = p ^ n :=
  (hG.to_subgroup K).index (H.subgroupOf K)

/-- If `c ∉ H` then `(δ * c) ^ k ∈ H` forces `p ∣ k` (paper, Lemma 3.3: `q ∣ m`). -/
theorem prime_dvd_of_transition_pow_mem [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hclass : commutator G ≤ Subgroup.center G) (H : Subgroup G) {c δ : G} (hδ : δ ∈ H)
    (hc : c ∉ H) {k : ℕ} (hk : (δ * c) ^ k ∈ H) : p ∣ k := by
  by_contra hpk
  have hp : p.Prime := Fact.out
  have hcK : c ∈ H ⊔ Subgroup.zpowers c :=
    (le_sup_right : Subgroup.zpowers c ≤ _) (Subgroup.mem_zpowers c)
  have hHK : H ≤ H ⊔ Subgroup.zpowers c := le_sup_left
  have hz := mul_pow_mem_commutator hclass (H ⊔ Subgroup.zpowers c) (hHK hδ) hcK k
  have h1 : c ^ k ∈ H ⊔ ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ := by
    have e : c ^ k = (δ ^ k)⁻¹ * (((δ * c) ^ k * (δ ^ k * c ^ k)⁻¹)⁻¹ * (δ * c) ^ k) := by group
    rw [e]
    exact mul_mem ((le_sup_left : H ≤ _) (inv_mem (pow_mem hδ k)))
      (mul_mem ((le_sup_right : _ ≤ H ⊔ _) (inv_mem hz)) ((le_sup_left : H ≤ _) hk))
  obtain ⟨n, hn⟩ := (IsPGroup.iff_orderOf.mp hG) c
  have hcop : k.Coprime (orderOf c) := by
    rw [hn]
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk).symm
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  have h2 : c ∈ H ⊔ ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ := by
    have h := pow_mem h1 m
    rwa [hm] at h
  exact hc (mem_of_mem_sup_commutator hclass H c h2)

end FairTraversal
