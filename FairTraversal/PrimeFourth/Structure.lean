module

public import FairTraversal.Paths
public import FairTraversal.SmallOrder

/-!
# Groups of order `p ^ 4` and class three (paper, Lemma 4.1)

Only part of Lemma 4.1 is needed: with `D = commutator G`, `|D| = p ^ 2`, `D` is abelian,
`Z(G) ≤ D`, the class is at most three, and a subgroup `H` of order `p ^ 2` that is not normal
has `M = H D` of index `p`. The centralizer `A = C_G(D)`, the exponent statements and the
identification of `G / Z` are not used: the two cases of the paper's proof of Theorem 4.5
(`Z ≤ H` and `H ⊓ Z = 1`) are replaced by `not_both_mem`.
-/

@[expose] public section

namespace FairTraversal

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- A nontrivial subgroup of a subgroup of prime order is the whole subgroup. -/
private theorem structure_eq_of_le_of_card_prime {p : ℕ} [hp : Fact p.Prime] {K L : Subgroup G}
    (hK : Nat.card K = p) (hLK : L ≤ K) (hL : L ≠ ⊥) : L = K := by
  have : Finite K := Nat.finite_of_card_ne_zero (hK ▸ hp.out.ne_zero)
  refine Subgroup.eq_of_le_of_card_ge hLK ?_
  have hd : Nat.card L ∣ p := hK ▸ Subgroup.card_dvd_of_le hLK
  rcases (Nat.dvd_prime hp.out).mp hd with h | h
  · exact absurd (Subgroup.card_eq_one.mp h) hL
  · rw [hK, h]

/-- A subgroup of index `p` of a finite `p`-group is normal. -/
private theorem structure_normal_of_index_eq [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hG : IsPGroup p G) {M : Subgroup G} (hM : M.index = p) : M.Normal := by
  have := hG.isNilpotent
  exact Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent
    (Subgroup.isCoatom_of_index_prime (hM ▸ hp.out))

/-- A subgroup of index `p` of a finite `p`-group contains the commutator subgroup. -/
private theorem structure_commutator_le_of_index_eq [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hG : IsPGroup p G) {M : Subgroup G} (hM : M.index = p) : commutator G ≤ M := by
  have hn : M.Normal := structure_normal_of_index_eq hG hM
  rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
  have : IsCyclic (G ⧸ M) := isCyclic_of_prime_card (p := p) (by rw [← Subgroup.index_eq_card, hM])
  exact IsCyclic.isMulCommutative

/-- A nonabelian group is not cyclic. -/
theorem not_isCyclic_of_not_commutator_le_center
    (hclass : ¬ commutator G ≤ Subgroup.center G) : ¬ IsCyclic G := by
  intro h
  apply hclass
  have hc : IsMulCommutative G := IsCyclic.isMulCommutative
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  have hab : Commute a b := isMulCommutative_iff.mp hc a b
  rw [commutatorElement_eq_one_iff_commute.mpr hab]
  exact one_mem _

/-- A subgroup containing the commutator subgroup is normal. -/
theorem normal_of_commutator_le {M : Subgroup G} (h : commutator G ≤ M) : M.Normal := by
  refine ⟨fun m hm g => ?_⟩
  have h1 : g * m * g⁻¹ = ⁅g, m⁆ * m := by
    simp only [commutatorElement_def]
    group
  rw [h1]
  exact mul_mem (h (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top m))) hm

/-- In a finite `p`-group the commutator subgroup consists of non-generators:
`H ⊔ commutator G = ⊤` forces `H = ⊤`. -/
theorem sup_commutator_ne_top [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {H : Subgroup G} (hH : H ≠ ⊤) : H ⊔ commutator G ≠ ⊤ := by
  have := hG.isNilpotent
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have hidx : M.index = p := hG.isCoatom_iff_index_eq_prime.mp hM
  have hD := structure_commutator_le_of_index_eq hG hidx
  intro h
  exact hM.1 (top_le_iff.mp (h ▸ sup_le hHM hD))

/-- A finite `p`-group with cyclic abelianization is commutative. -/
private theorem structure_commute_of_index_commutator_dvd [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hG : IsPGroup p G) (h : (commutator G).index ∣ p) (a b : G) : a * b = b * a := by
  have : IsCyclic (G ⧸ commutator G) :=
    isCyclic_of_card_dvd_prime (p := p) (by rwa [← Subgroup.index_eq_card])
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := G ⧸ commutator G)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have htop : Subgroup.zpowers x = ⊤ := by
    by_contra hne
    refine sup_commutator_ne_top hG hne (eq_top_iff.mpr fun g _ => ?_)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hq (g : G ⧸ commutator G))
    have h1 : (x ^ k)⁻¹ * g ∈ commutator G := by
      refine QuotientGroup.eq.mp ?_
      rw [QuotientGroup.mk_zpow]
      exact hk
    have h2 : g = x ^ k * ((x ^ k)⁻¹ * g) := by group
    rw [h2]
    exact Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers x k) h1
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top a)
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top b)
  exact zpow_mul_comm x i j

/-- The commutator subgroup of a group of order `p ^ 4` has order dividing `p ^ 2`. -/
private theorem structure_card_commutator_dvd_sq [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hcard : Nat.card G = p ^ 4) : Nat.card (commutator G) ∣ p ^ 2 := by
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hmul := (commutator G).card_mul_index
  rw [hcard] at hmul
  obtain ⟨j, hj, hidx⟩ := (Nat.dvd_prime_pow hp.out).1 (Dvd.intro_left _ hmul)
  by_cases hj1 : j ≤ 1
  · have hdvd : (commutator G).index ∣ p := by
      rw [hidx]
      exact (pow_dvd_pow p hj1).trans (by simp)
    have hbot : commutator G = ⊥ := by
      rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
      intro a _ b _
      have hab : Commute a b := structure_commute_of_index_commutator_dvd hG hdvd a b
      rw [commutatorElement_eq_one_iff_commute.mpr hab]
      exact one_mem _
    rw [Subgroup.card_eq_one.mpr hbot]
    exact one_dvd _
  · rw [hidx] at hmul
    have h2 : p ^ 4 = p ^ (4 - j) * p ^ j := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2] at hmul
    rw [Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) hmul]
    exact pow_dvd_pow p (by omega)

/-- In class three and order `p ^ 4` the centre has order `p`. -/
private theorem structure_card_center [Finite G] {p : ℕ} [Fact p.Prime]
    (hcard : Nat.card G = p ^ 4) (hclass : ¬ commutator G ≤ Subgroup.center G) :
    Nat.card (Subgroup.center G) = p := by
  obtain ⟨k, hk, hcen, hidx⟩ := exists_card_center_eq (n := 3) hcard
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa using hcen
  · exact absurd (commutator_le_center_of_index_center_dvd (p := p)
      (hidx ▸ pow_dvd_pow p (by omega))) hclass

/-- A group of order `p ^ 4` has class at most three. -/
theorem commutatorElement_triple_eq_one [Finite G] {p : ℕ} [Fact p.Prime]
    (hcard : Nat.card G = p ^ 4) (x y z w : G) : ⁅x, ⁅y, ⁅z, w⁆⁆⁆ = 1 := by
  have hp : p.Prime := Fact.out
  have hu : ⁅y, ⁅z, w⁆⁆ ∈ Subgroup.center G := by
    by_cases hclass : commutator G ≤ Subgroup.center G
    · have hzw : ⁅z, w⁆ ∈ Subgroup.center G :=
        hclass (Subgroup.commutator_mem_commutator (Subgroup.mem_top z) (Subgroup.mem_top w))
      have hc : Commute y ⁅z, w⁆ := Subgroup.mem_center_iff.mp hzw y
      rw [commutatorElement_eq_one_iff_commute.mpr hc]
      exact one_mem _
    · have hZ := structure_card_center hcard hclass
      have hq : Nat.card (G ⧸ Subgroup.center G) = p ^ 3 := by
        have hmul := (Subgroup.center G).card_mul_index
        rw [hZ, hcard, Subgroup.index_eq_card] at hmul
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hmul]; ring)
      have hc := commutator_le_center_of_card_prime_cube hq
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' (Subgroup.center G) ⁅y, ⁅z, w⁆⁆ = 1
      rw [map_commutatorElement, map_commutatorElement]
      have hzw := hc (Subgroup.commutator_mem_commutator
        (Subgroup.mem_top (QuotientGroup.mk' (Subgroup.center G) z))
        (Subgroup.mem_top (QuotientGroup.mk' (Subgroup.center G) w)))
      have hc' : Commute (QuotientGroup.mk' (Subgroup.center G) y)
          ⁅QuotientGroup.mk' (Subgroup.center G) z, QuotientGroup.mk' (Subgroup.center G) w⁆ :=
        Subgroup.mem_center_iff.mp hzw _
      exact commutatorElement_eq_one_iff_commute.mpr hc'
  have hc : Commute x ⁅y, ⁅z, w⁆⁆ := Subgroup.mem_center_iff.mp hu x
  exact commutatorElement_eq_one_iff_commute.mpr hc

/-- The commutator subgroup of a group of order `p ^ 4` and class three has order `p ^ 2`. -/
theorem card_commutator_eq_sq [Finite G] {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 4)
    (hclass : ¬ commutator G ≤ Subgroup.center G) : Nat.card (commutator G) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have := hG.isNilpotent
  obtain ⟨m, hm, hD⟩ := (Nat.dvd_prime_pow hp).1 (structure_card_commutator_dvd_sq hcard)
  have hbot : commutator G ≠ ⊥ := fun h => hclass (h ▸ bot_le)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hbot (Subgroup.card_eq_one.mp (by simpa using hD))
  have hm1 : m ≠ 1 := by
    rintro rfl
    have h1 := Group.IsNilpotent.inf_center_ne_bot_of_normal hbot
    have h2 := structure_eq_of_le_of_card_prime (by simpa using hD) inf_le_left h1
    exact hclass (inf_eq_left.mp h2)
  have hm2 : m = 2 := by omega
  rw [hD, hm2]

/-- The commutator subgroup of a group of order `p ^ 4` is abelian. -/
theorem commutator_commute [Finite G] {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 4)
    {x y : G} (hx : x ∈ commutator G) (hy : y ∈ commutator G) : x * y = y * x := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm, hD⟩ := (Nat.dvd_prime_pow hp).1 (structure_card_commutator_dvd_sq hcard)
  have hc : IsMulCommutative (commutator G) := by
    by_cases hm2 : m = 2
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (hm2 ▸ hD)
    · have : IsCyclic (commutator G) :=
        isCyclic_of_card_dvd_prime (p := p) (by
          rw [hD]
          exact (pow_dvd_pow p (by omega : m ≤ 1)).trans (by simp))
      exact IsCyclic.isMulCommutative
  exact congrArg Subtype.val (isMulCommutative_iff.mp hc ⟨x, hx⟩ ⟨y, hy⟩)

/-- In class three and order `p ^ 4` the centre lies in the commutator subgroup. -/
theorem center_le_commutator [Finite G] {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 4)
    (hclass : ¬ commutator G ≤ Subgroup.center G) : Subgroup.center G ≤ commutator G := by
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have := hG.isNilpotent
  have hZ := structure_card_center hcard hclass
  have hbot : commutator G ≠ ⊥ := fun h => hclass (h ▸ bot_le)
  have h1 := Group.IsNilpotent.inf_center_ne_bot_of_normal hbot
  have h2 := structure_eq_of_le_of_card_prime hZ inf_le_right h1
  exact inf_eq_right.mp h2

/-- For `H` of order `p ^ 2` and not normal, `M = H D` has index `p`. -/
theorem index_sup_commutator [Finite G] {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 4)
    (hclass : ¬ commutator G ≤ Subgroup.center G) {H : Subgroup G} (hH : Nat.card H = p ^ 2)
    (hnn : ¬ H.Normal) : (H ⊔ commutator G).index = p := by
  have hp : p.Prime := Fact.out
  have hD := card_commutator_eq_sq hcard hclass
  have hne : H ≠ ⊤ := by
    rintro rfl
    exact hnn (by infer_instance)
  have hMne := sup_commutator_ne_top (IsPGroup.of_card hcard) hne
  have hmul := (H ⊔ commutator G).card_mul_index
  rw [hcard] at hmul
  obtain ⟨j, hj, hidx⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ hmul)
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hMne (Subgroup.index_eq_one.mp (by simpa using hidx))
  have hcM : Nat.card ↥(H ⊔ commutator G) = p ^ (4 - j) := by
    rw [hidx] at hmul
    have h2 : p ^ 4 = p ^ (4 - j) * p ^ j := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul
  have hle : 2 ≤ 4 - j := by
    have h3 := Subgroup.card_dvd_of_le (le_sup_right : commutator G ≤ H ⊔ commutator G)
    rw [hD, hcM] at h3
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h3
  have hj2 : j ≠ 2 := by
    rintro rfl
    have e1 : commutator G = H ⊔ commutator G :=
      Subgroup.eq_of_le_of_card_ge le_sup_right (by rw [hcM, hD])
    have hHD : H ≤ commutator G := le_sup_left.trans e1.ge
    have e2 : H = commutator G := Subgroup.eq_of_le_of_card_ge hHD (by rw [hD, hH])
    exact hnn (by rw [e2]; infer_instance)
  have hj1 : j = 1 := by omega
  rw [hidx, hj1, pow_one]

/-- `H` has index `p` in `M = H D` and is normal in it. -/
theorem relIndex_sup_commutator [Finite G] {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 4)
    (hclass : ¬ commutator G ≤ Subgroup.center G) {H : Subgroup G} (hH : Nat.card H = p ^ 2)
    (hnn : ¬ H.Normal) :
    H.relIndex (H ⊔ commutator G) = p ∧ (H.subgroupOf (H ⊔ commutator G)).Normal := by
  have hp : p.Prime := Fact.out
  have hidx := index_sup_commutator hcard hclass hH hnn
  have hHi : H.index = p ^ 2 := by
    have hmul := H.card_mul_index
    rw [hH, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hmul]; ring)
  have hrel : H.relIndex (H ⊔ commutator G) = p := by
    have e := Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ commutator G)
    rw [hidx, hHi] at e
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by rw [e]; ring)
  refine ⟨hrel, ?_⟩
  have hcM : Nat.card ↥(H ⊔ commutator G) = p ^ 3 := by
    have hmul := (H ⊔ commutator G).card_mul_index
    rw [hidx, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by rw [hmul]; ring)
  exact structure_normal_of_index_eq (IsPGroup.of_card hcM) hrel

/-- `H ⊓ D` has index `p` in `H` and is normal in it. -/
theorem relIndex_inf_commutator [Finite G] {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 4)
    (hclass : ¬ commutator G ≤ Subgroup.center G) {H : Subgroup G} (hH : Nat.card H = p ^ 2)
    (hnn : ¬ H.Normal) :
    (H ⊓ commutator G).relIndex H = p ∧ ((H ⊓ commutator G).subgroupOf H).Normal := by
  have hp : p.Prime := Fact.out
  have hidx := index_sup_commutator hcard hclass hH hnn
  have hD := card_commutator_eq_sq hcard hclass
  have hDi : (commutator G).index = p ^ 2 := by
    have hmul := (commutator G).card_mul_index
    rw [hD, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hmul]; ring)
  refine ⟨?_, ?_⟩
  · rw [Subgroup.inf_relIndex_left, ← Subgroup.relIndex_sup_right]
    have e := Subgroup.relIndex_mul_index (le_sup_right : commutator G ≤ H ⊔ commutator G)
    rw [hidx, hDi] at e
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by rw [e]; ring)
  · rw [Subgroup.inf_subgroupOf_left]
    infer_instance

/-- Conjugation by `c ^ (j + 1)` in terms of conjugation by `c ^ j`. -/
private theorem structure_conj_pow_succ (c x : G) (j : ℕ) :
    c ^ (j + 1) * x * (c ^ (j + 1))⁻¹ = c ^ j * ⁅c, x⁆ * (c ^ j)⁻¹ * (c ^ j * x * (c ^ j)⁻¹) := by
  simp only [commutatorElement_def, pow_succ]
  group

/-- An element commuting with `c` is fixed by conjugation by `c ^ j`. -/
private theorem structure_conj_pow_of_commutator_eq_one {c x : G} (h : ⁅c, x⁆ = 1) (j : ℕ) :
    c ^ j * x * (c ^ j)⁻¹ = x := by
  have hc : Commute (c ^ j) x := (commutatorElement_eq_one_iff_commute.mp h).pow_left j
  rw [hc.eq, mul_inv_cancel_right]

/-- The linear case of `functional_conj_pow`. -/
private theorem structure_functional_conj_pow_linear {A : Type*} [AddCommGroup A] (M : Subgroup G)
    [hM : M.Normal] {c x : G} (hx : x ∈ M) (L : G → A)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) (h2 : ⁅c, ⁅c, x⁆⁆ = 1) (j : ℕ) :
    L (c ^ j * x * (c ^ j)⁻¹) = L x + j • L ⁅c, x⁆ := by
  have hx1 : ⁅c, x⁆ ∈ M := by
    rw [commutatorElement_def]
    exact mul_mem (hM.conj_mem x hx c) (inv_mem hx)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [structure_conj_pow_succ, hadd _ (hM.conj_mem _ hx1 _) _ (hM.conj_mem _ hx _), ih,
      structure_conj_pow_of_commutator_eq_one h2, succ_nsmul]
    abel

/-- **Binomial expansion of conjugation** (paper, proof of Theorem 4.5: `T = 1 + N`, `N³ = 0`).
For an additive functional `L` on a normal subgroup `M ∋ δ`, if the triple commutator of `c` with
`δ` is trivial then `L (c ^ j δ c ^ (-j)) = L δ + j L ⁅c, δ⁆ + binom(j, 2) L ⁅c, ⁅c, δ⁆⁆`. -/
theorem functional_conj_pow {A : Type*} [AddCommGroup A] (M : Subgroup G) [M.Normal] {c δ : G}
    (hδ : δ ∈ M) (L : G → A) (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y)
    (h3 : ⁅c, ⁅c, ⁅c, δ⁆⁆⁆ = 1) (j : ℕ) :
    L (c ^ (j : ℤ) * δ * c ^ (-(j : ℤ))) = L δ + j • L ⁅c, δ⁆ + (j.choose 2) • L ⁅c, ⁅c, δ⁆⁆ := by
  have hM : M.Normal := inferInstance
  have hδ1 : ⁅c, δ⁆ ∈ M := by
    rw [commutatorElement_def]
    exact mul_mem (hM.conj_mem δ hδ c) (inv_mem hδ)
  rw [zpow_neg, zpow_natCast]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [structure_conj_pow_succ, hadd _ (hM.conj_mem _ hδ1 _) _ (hM.conj_mem _ hδ _), ih,
      structure_functional_conj_pow_linear M hδ1 L hadd h3, Nat.choose_succ_succ' j 1,
      Nat.choose_one_right, succ_nsmul, add_nsmul]
    abel

/-- **Admissibility** (replaces the two cases of the paper's proof of Theorem 4.5). If `H` has
order `p ^ 2`, is not normal, generates `G` with `c`, and `δ ∈ H` is not in the commutator
subgroup, then `⁅c, δ⁆` and `⁅c, ⁅c, δ⁆⁆` are not both in `H`. -/
theorem not_both_mem [Finite G] {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 4)
    (hclass : ¬ commutator G ≤ Subgroup.center G) {H : Subgroup G} (hH : Nat.card H = p ^ 2)
    (hnn : ¬ H.Normal) {c δ : G} (hgen : H ⊔ Subgroup.zpowers c = ⊤) (hδ : δ ∈ H)
    (hδD : δ ∉ commutator G) : ¬ (⁅c, δ⁆ ∈ H ∧ ⁅c, ⁅c, δ⁆⁆ ∈ H) := by
  rintro ⟨h1, h2⟩
  have hp : p.Prime := Fact.out
  have hD1 : ⁅c, δ⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top δ)
  have hHc : IsMulCommutative H := IsPGroup.isMulCommutative_of_card_eq_prime_sq hH
  have hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (isMulCommutative_iff.mp hHc ⟨a, ha⟩ ⟨b, hb⟩)
  -- `⁅c, δ⁆ ≠ 1`, as otherwise `δ` is central
  have hne : ⁅c, δ⁆ ≠ 1 := by
    intro h
    have hcδ : Commute c δ := commutatorElement_eq_one_iff_commute.mp h
    have hle : H ⊔ Subgroup.zpowers c ≤ Subgroup.centralizer {δ} := by
      refine sup_le (fun a ha => ?_) (Subgroup.zpowers_le.mpr ?_)
      · exact Subgroup.mem_centralizer_singleton_iff.mpr (hcomm a ha δ hδ)
      · exact Subgroup.mem_centralizer_singleton_iff.mpr hcδ.eq
    rw [hgen] at hle
    have hcen : δ ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact Subgroup.mem_centralizer_singleton_iff.mp (hle (Subgroup.mem_top g))
    exact hδD (center_le_commutator hcard hclass hcen)
  -- the elements of `H` that `c` conjugates into `H`
  have hconj : ∀ x : G, c * x * c⁻¹ = ⁅c, x⁆ * x := fun x => by
    simp only [commutatorElement_def]
    group
  let K : Subgroup G := H ⊓ H.comap (MulAut.conj c).toMonoidHom
  have hKmem : ∀ x, x ∈ K ↔ x ∈ H ∧ c * x * c⁻¹ ∈ H := fun x => Iff.rfl
  have hδK : δ ∈ K := (hKmem δ).mpr ⟨hδ, by rw [hconj]; exact mul_mem h1 hδ⟩
  have h1K : ⁅c, δ⁆ ∈ K := (hKmem _).mpr ⟨h1, by rw [hconj]; exact mul_mem h2 h1⟩
  have hKle : K ≤ H := inf_le_left
  have hKH : K = H := by
    by_contra hKne
    obtain ⟨m, hm, hK⟩ := (Nat.dvd_prime_pow hp).1 (hH ▸ Subgroup.card_dvd_of_le hKle)
    have hm2 : m ≠ 2 := by
      rintro rfl
      exact hKne (Subgroup.eq_of_le_of_card_ge hKle (by rw [hK, hH]))
    have hm0 : m ≠ 0 := by
      rintro rfl
      have hKbot : K = ⊥ := Subgroup.card_eq_one.mp (by simpa using hK)
      rw [hKbot] at h1K
      exact hne (Subgroup.mem_bot.mp h1K)
    have hK1 : Nat.card K = p := by
      have hm1 : m = 1 := by omega
      rw [hK, hm1, pow_one]
    have hKD : K ⊓ commutator G = K :=
      structure_eq_of_le_of_card_prime hK1 inf_le_left fun h =>
        hne (Subgroup.mem_bot.mp (h ▸ (⟨h1K, hD1⟩ : ⁅c, δ⁆ ∈ K ⊓ commutator G)))
    exact hδD ((inf_eq_left.mp hKD) hδK)
  have hcn : c ∈ Subgroup.normalizer (H : Set G) :=
    Subgroup.mem_normalizer_fintype fun n hn => by
      have hnK : n ∈ K := by
        rw [hKH]
        exact hn
      exact ((hKmem n).mp hnK).2
  have hle : H ⊔ Subgroup.zpowers c ≤ Subgroup.normalizer (H : Set G) :=
    sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hcn)
  rw [hgen, top_le_iff] at hle
  exact hnn (Subgroup.normalizer_eq_top_iff.mp hle)

end FairTraversal
