module

public import FairTraversal.ClassTwo.Commutator

/-!
# The functional detecting generators of the relative defect

Paper, proof of Lemma 3.5: for `K = ⟨H, c⟩` of class at most two with cyclic `⁅K, K⁆`, the
composite of `B : H → W = ⁅K, K⁆ / (⁅K, K⁆ ⊓ H)` with `W → W / pW` is a homomorphism `H → 𝔽_p`
which is nonzero when `W ≠ 0`, and `B δ` generates `W` whenever it is nonzero at `δ`.
"`B δ` generates `W`" is written `⁅K, K⁆ ≤ H ⊔ zpowers ⁅c, δ⁆`.
-/

@[expose] public section

namespace FairTraversal

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- In a `p`-group, `x` is a power of `x ^ k` when `p ∤ k`. -/
private theorem mem_zpowers_zpow_of_not_dvd {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (x : G)
    {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) : x ∈ Subgroup.zpowers (x ^ k) := by
  obtain ⟨n, hn⟩ := hG x
  have hp : p.Prime := Fact.out
  have hcop : IsCoprime k ((p : ℤ) ^ n) :=
    (((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd).mpr hk).symm.pow_right
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : x ^ ((p : ℤ) ^ n) = 1 := by
    rw [← Nat.cast_pow, zpow_natCast]
    exact hn
  have h2 : x ^ (a * k + b * (p : ℤ) ^ n) = x := by rw [hab, zpow_one]
  rw [zpow_add, mul_comm b, zpow_mul x ((p : ℤ) ^ n) b, h1, one_zpow, mul_one, mul_comm a,
    zpow_mul] at h2
  exact Subgroup.mem_zpowers_iff.mpr ⟨a, h2⟩

/-- A normal subgroup `N` of `H` of index dividing `p` is the kernel of an additive functional
on `H`. -/
theorem exists_functional_of_relIndex_dvd_prime [Finite G] {p : ℕ} [Fact p.Prime]
    (H N : Subgroup G) (hN : N ≤ H) (hnormal : (N.subgroupOf H).Normal) (hidx : N.relIndex H ∣ p) :
    ∃ f : G → ZMod p, (∀ x ∈ H, ∀ y ∈ H, f (x * y) = f x + f y) ∧ ∀ x ∈ H, f x = 0 ↔ x ∈ N := by
  classical
  have hp : p.Prime := Fact.out
  rcases (Nat.dvd_prime hp).mp hidx with h1 | hpi
  · have hHN : H ≤ N := Subgroup.relIndex_eq_one.mp h1
    exact ⟨fun _ => 0, fun _ _ _ _ => by simp, fun x hx => ⟨fun _ => hHN hx, fun _ => rfl⟩⟩
  · have hcard : Nat.card (↥H ⧸ N.subgroupOf H) = p := by
      rw [← Subgroup.index_eq_card]
      exact hpi
    have hZ : Nat.card (Multiplicative (ZMod p)) = p := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    let e : (↥H ⧸ N.subgroupOf H) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hcard hZ
    refine ⟨fun x => if hx : x ∈ H then Multiplicative.toAdd (e (QuotientGroup.mk ⟨x, hx⟩)) else 0,
      fun x hx y hy => ?_, fun x hx => ?_⟩
    · simp only [hx, hy, mul_mem hx hy, ↓reduceDIte]
      rw [← toAdd_mul, ← map_mul, ← QuotientGroup.mk_mul]
      rfl
    · simp only [hx, ↓reduceDIte]
      rw [toAdd_eq_zero, EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff,
        Subgroup.mem_subgroupOf]

/-- The kernel of `H → W → W / pW`: a normal subgroup `N` of `H` of index `1` or `p` such that
`⁅c, δ⁆` generates `⁅K, K⁆` modulo `H` for every `δ ∈ H` outside `N`; it is proper when
`⁅K, K⁆ ≰ H`. With `D = ⁅K, K⁆` (cyclic and central) one can take
`N = {h ∈ H | ⁅c, h⁆ ∈ (H ⊓ D) ⊔ D ^ p}`. -/
theorem exists_defect_kernel [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hclass : commutator G ≤ Subgroup.center G) (hcyc : IsCyclic (commutator G))
    (H : Subgroup G) (c : G) :
    ∃ N : Subgroup G, N ≤ H ∧ (N.subgroupOf H).Normal ∧ N.relIndex H ∣ p ∧
      (∀ δ ∈ H, δ ∉ N →
        ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ ≤ H ⊔ Subgroup.zpowers ⁅c, δ⁆) ∧
      (¬ ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ ≤ H → N ≠ H) := by
  have hp : p.Prime := Fact.out
  have hcK : c ∈ H ⊔ Subgroup.zpowers c :=
    (le_sup_right : Subgroup.zpowers c ≤ _) (Subgroup.mem_zpowers c)
  have hHK : H ≤ H ⊔ Subgroup.zpowers c := le_sup_left
  obtain ⟨D, hD⟩ : ∃ D : Subgroup G, D = ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ :=
    ⟨_, rfl⟩
  rw [← hD]
  have hDcomm : D ≤ commutator G := by
    rw [hD, commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  have hDcen : D ≤ Subgroup.center G := hDcomm.trans hclass
  have hDcyc : IsCyclic ↥D :=
    isCyclic_of_injective (Subgroup.inclusion hDcomm) (Subgroup.inclusion_injective hDcomm)
  obtain ⟨⟨d, hdD⟩, hgen⟩ := IsCyclic.exists_generator (α := ↥D)
  have hd : ∀ x ∈ D, x ∈ Subgroup.zpowers d := fun x hx => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨x, hx⟩)
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩
  have hcomD : ∀ h ∈ H, ⁅c, h⁆ ∈ D := fun h hh => by
    rw [hD]
    exact Subgroup.commutator_mem_commutator hcK (hHK hh)
  obtain ⟨E, hE⟩ : ∃ E : Subgroup G, E = (H ⊓ D) ⊔ Subgroup.zpowers (d ^ p) := ⟨_, rfl⟩
  have hzcen : Subgroup.zpowers (d ^ p) ≤ Subgroup.center G :=
    Subgroup.zpowers_le.mpr (pow_mem (hDcen hdD) p)
  have hzn : (Subgroup.zpowers (d ^ p)).Normal := Subgroup.normal_of_le_center hzcen
  have hEcen : E ≤ Subgroup.center G := by
    rw [hE]
    exact sup_le (inf_le_right.trans hDcen) hzcen
  have hEn : E.Normal := Subgroup.normal_of_le_center hEcen
  have hdpE : d ^ p ∈ E := by
    rw [hE]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  let φ : G →* G ⧸ E := MonoidHom.mk' (fun h => (QuotientGroup.mk ⁅c, h⁆ : G ⧸ E))
    (fun a b => by rw [commutatorElement_mul_right hclass, QuotientGroup.mk_mul])
  have hφ : ∀ h, h ∈ φ.ker ↔ ⁅c, h⁆ ∈ E := fun h => by
    rw [MonoidHom.mem_ker]
    exact QuotientGroup.eq_one_iff _
  refine ⟨φ.ker ⊓ H, inf_le_right, ?_, ?_, fun δ hδ hδN => ?_, fun hDH hNH => hDH ?_⟩
  · rw [Subgroup.inf_subgroupOf_right]
    infer_instance
  · rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
    have hle : H.map φ ≤ Subgroup.zpowers (QuotientGroup.mk d : G ⧸ E) := by
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hd _ (hcomD h hh))
      refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
      change _ = (QuotientGroup.mk ⁅c, h⁆ : G ⧸ E)
      rw [← hk, QuotientGroup.mk_zpow]
    refine (Subgroup.card_dvd_of_le hle).trans ?_
    rw [Nat.card_zpowers]
    apply orderOf_dvd_of_pow_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hdpE
  · have hu : ⁅c, δ⁆ ∉ E := fun h => hδN ⟨(hφ δ).2 h, hδ⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hd _ (hcomD δ hδ))
    have hpk : ¬ (p : ℤ) ∣ k := by
      rintro ⟨j, rfl⟩
      apply hu
      rw [← hk, zpow_mul, zpow_natCast]
      exact zpow_mem hdpE j
    have hdu : d ∈ Subgroup.zpowers ⁅c, δ⁆ := by
      rw [← hk]
      exact mem_zpowers_zpow_of_not_dvd hG d hpk
    intro x hx
    exact (le_sup_right : Subgroup.zpowers ⁅c, δ⁆ ≤ H ⊔ _)
      ((Subgroup.zpowers_le.mpr hdu) (hd x hx))
  · have hall : ∀ h ∈ H, ⁅c, h⁆ ∈ E := fun h hh => by
      have hh' : h ∈ φ.ker ⊓ H := by rw [hNH]; exact hh
      exact (hφ h).1 hh'.1
    have hHH : ⁅H, H⁆ ≤ H ⊓ D := by
      refine le_inf (Subgroup.commutator_le.mpr fun x hx y hy => ?_) ?_
      · rw [commutatorElement_def]
        exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
      · rw [hD]
        exact Subgroup.commutator_mono hHK hHK
    have hDE : D ≤ E := by
      rw [hD]
      refine (commutator_sup_zpowers_le hclass H c).trans (sup_le ?_ ?_)
      · rw [hE]
        exact hHH.trans le_sup_left
      · rw [Subgroup.closure_le]
        rintro _ ⟨h, hh, rfl⟩
        exact hall h hh
    have hdE := hDE hdD
    rw [hE] at hdE
    obtain ⟨a, ha, z, hz, haz⟩ := Subgroup.mem_sup_of_normal_right.mp hdE
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have ha' : a = d ^ (1 - (p : ℤ) * j) := by
      rw [zpow_sub, zpow_one, zpow_mul, zpow_natCast]
      exact eq_mul_inv_of_mul_eq haz
    have hpk : ¬ (p : ℤ) ∣ 1 - (p : ℤ) * j := fun h => by
      have h1 : (p : ℤ) ∣ 1 := by simpa using dvd_add h (dvd_mul_right (p : ℤ) j)
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
    have hdH : d ∈ H := by
      have h := mem_zpowers_zpow_of_not_dvd hG d hpk
      rw [← ha'] at h
      exact (Subgroup.zpowers_le.mpr ha.1) h
    intro x hx
    exact (Subgroup.zpowers_le.mpr hdH) (hd x hx)

/-- The functional `H → W → W / pW` of Lemma 3.5. -/
theorem exists_detecting_functional [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hclass : commutator G ≤ Subgroup.center G) (hcyc : IsCyclic (commutator G))
    (H : Subgroup G) (c : G) :
    ∃ f : G → ZMod p, (∀ x ∈ H, ∀ y ∈ H, f (x * y) = f x + f y) ∧
      (∀ δ ∈ H, f δ ≠ 0 →
        ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ ≤ H ⊔ Subgroup.zpowers ⁅c, δ⁆) ∧
      (¬ ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ ≤ H → ∃ x ∈ H, f x ≠ 0) := by
  obtain ⟨N, hNH, hnorm, hidx, hdet, hne⟩ := exists_defect_kernel hG hclass hcyc H c
  obtain ⟨f, hadd, hker⟩ := exists_functional_of_relIndex_dvd_prime H N hNH hnorm hidx
  refine ⟨f, hadd, fun δ hδ hf => hdet δ hδ fun hN => hf ((hker δ hδ).2 hN), fun hD => ?_⟩
  by_contra hall
  refine hne hD (le_antisymm hNH fun x hx => (hker x hx).1 ?_)
  by_contra hfx
  exact hall ⟨x, hx, hfx⟩

end FairTraversal
