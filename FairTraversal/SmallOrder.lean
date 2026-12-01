module

public import FairTraversal.Defs

/-!
# Groups of order `p ^ 3` and class-two groups of order `p ^ 4` (paper, Corollary 3.2)

Both have class at most two with cyclic commutator subgroup. The statements hold for every
prime `p`.
-/

@[expose] public section

namespace FairTraversal

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- If `H < K` and the index of `H` divides `p ^ (j + 1)`, the index of `K` divides `p ^ j`. -/
private theorem index_dvd_of_lt {p : ℕ} [hp : Fact p.Prime] {H K : Subgroup G} {j : ℕ}
    (hlt : H < K) (h : H.index ∣ p ^ (j + 1)) : K.index ∣ p ^ j := by
  have e := Subgroup.relIndex_mul_index hlt.le
  have h1 : H.relIndex K ≠ 1 := fun h' => hlt.not_ge (Subgroup.relIndex_eq_one.mp h')
  have h2 : H.relIndex K ∣ p ^ (j + 1) := (Dvd.intro _ e).trans h
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 h2
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact h1 (by simpa using hm)
  have h3 : p ∣ H.relIndex K := hm ▸ dvd_pow_self p hm0
  have h4 : p * K.index ∣ p * p ^ j := by
    rw [← pow_succ']
    exact (mul_dvd_mul_right h3 _).trans (e ▸ h)
  exact (mul_dvd_mul_iff_left hp.out.ne_zero).mp h4

/-- A central commutator `⁅x, h⁆` makes `⁅x, ·⁆` multiplicative at `h`. -/
private theorem commutatorElement_mul_right_of_mem_center (x g h : G)
    (hz : ⁅x, h⁆ ∈ Subgroup.center G) : ⁅x, g * h⁆ = ⁅x, g⁆ * ⁅x, h⁆ := by
  have h1 : ⁅x, g * h⁆ = ⁅x, g⁆ * (g * ⁅x, h⁆ * g⁻¹) := by
    simp only [commutatorElement_def]
    group
  rw [h1, Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]

/-- A central commutator `⁅h, y⁆` makes `⁅·, y⁆` multiplicative at `h`. -/
private theorem commutatorElement_mul_left_of_mem_center (g h y : G)
    (hz : ⁅h, y⁆ ∈ Subgroup.center G) : ⁅g * h, y⁆ = ⁅g, y⁆ * ⁅h, y⁆ := by
  have h1 : ⁅g * h, y⁆ = g * ⁅h, y⁆ * g⁻¹ * ⁅g, y⁆ := by
    simp only [commutatorElement_def]
    group
  rw [h1, Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right,
    Subgroup.mem_center_iff.mp hz ⁅g, y⁆]

private theorem commutatorElement_mem_center (hclass : commutator G ≤ Subgroup.center G)
    (x y : G) : ⁅x, y⁆ ∈ Subgroup.center G :=
  hclass (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

/-- In a class-two group whose centre has index dividing `p ^ 2`, every commutator `⁅x, g⁆` is a
power of `⁅x, y⁆` as soon as `x` and `y` do not commute. -/
private theorem commutatorElement_mem_zpowers {p : ℕ} [Fact p.Prime]
    (hclass : commutator G ≤ Subgroup.center G) (h : (Subgroup.center G).index ∣ p ^ 2)
    {x y : G} (hxy : ¬Commute x y) (g : G) : ⁅x, g⁆ ∈ Subgroup.zpowers ⁅x, y⁆ := by
  have hz := commutatorElement_mem_center hclass
  let T : Subgroup G :=
    { carrier := {g | ⁅x, g⁆ ∈ Subgroup.zpowers ⁅x, y⁆}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [commutatorElement_mul_right_of_mem_center x a b (hz x b)]
        exact mul_mem ha hb
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have h1 := commutatorElement_mul_right_of_mem_center x a a⁻¹ (hz x a⁻¹)
        rw [mul_inv_cancel, commutatorElement_one_right] at h1
        rw [← inv_eq_of_mul_eq_one_right h1.symm]
        exact inv_mem ha }
  have hCT : Subgroup.centralizer {x} ≤ T := fun a ha => by
    have hc : Commute x a := (Subgroup.mem_centralizer_singleton_iff.mp ha).symm
    change ⁅x, a⁆ ∈ Subgroup.zpowers ⁅x, y⁆
    rw [commutatorElement_eq_one_iff_commute.mpr hc]
    exact one_mem _
  have hZC : Subgroup.center G < Subgroup.centralizer {x} := by
    refine lt_of_le_of_ne (Subgroup.center_le_centralizer _) fun heq => hxy ?_
    have hx : x ∈ Subgroup.center G := by
      rw [heq]
      exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
    exact (Subgroup.mem_center_iff.mp hx y).symm
  have hCT' : Subgroup.centralizer {x} < T := by
    refine lt_of_le_of_ne hCT fun heq => hxy ?_
    have hy : y ∈ Subgroup.centralizer {x} := by
      rw [heq]
      exact Subgroup.mem_zpowers _
    exact (Subgroup.mem_centralizer_singleton_iff.mp hy).symm
  have hT : T.index ∣ p ^ 0 := index_dvd_of_lt hCT' (index_dvd_of_lt hZC h)
  have hTtop : T = ⊤ := Subgroup.index_eq_one.mp (by simpa using hT)
  have hg : g ∈ T := hTtop ▸ Subgroup.mem_top g
  exact hg

/-- A finite group whose central quotient has order dividing `p ^ 2` has class at most two. -/
theorem commutator_le_center_of_index_center_dvd {p : ℕ} [Fact p.Prime] [Finite G]
    (h : (Subgroup.center G).index ∣ p ^ 2) : commutator G ≤ Subgroup.center G := by
  rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
  have hp : p.Prime := Fact.out
  rw [Subgroup.index_eq_card] at h
  obtain ⟨m, hm, hcard⟩ := (Nat.dvd_prime_pow hp).1 h
  by_cases hm2 : m = 2
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (hm2 ▸ hcard)
  · have : IsCyclic (G ⧸ Subgroup.center G) :=
      isCyclic_of_card_dvd_prime (p := p) (by
        rw [hcard]
        exact (pow_dvd_pow p (by omega : m ≤ 1)).trans (by simp))
    exact IsCyclic.isMulCommutative

/-- If the central quotient is generated by two elements modulo the centre, the commutator subgroup
is cyclic (generated by their commutator). Used when `G / Z(G)` has order `p ^ 2`. -/
theorem isCyclic_commutator_of_index_center_dvd {p : ℕ} [Fact p.Prime] [Finite G]
    (h : (Subgroup.center G).index ∣ p ^ 2) : IsCyclic (commutator G) := by
  have hclass := commutator_le_center_of_index_center_dvd (p := p) h
  have hz := commutatorElement_mem_center hclass
  suffices hc : ∃ c : G, commutator G ≤ Subgroup.zpowers c by
    obtain ⟨c, hc⟩ := hc
    exact isCyclic_of_injective (Subgroup.inclusion hc) (Subgroup.inclusion_injective hc)
  by_cases hex : ∃ a b : G, ¬Commute a b
  · obtain ⟨a, b, hab⟩ := hex
    have hba : ¬Commute b a := fun h' => hab h'.symm
    refine ⟨⁅a, b⁆, ?_⟩
    rw [commutator_def, Subgroup.commutator_le]
    -- commutators with `a` or `b` on the left
    have ha : ∀ g, ⁅a, g⁆ ∈ Subgroup.zpowers ⁅a, b⁆ :=
      commutatorElement_mem_zpowers hclass h hab
    have hb : ∀ g, ⁅b, g⁆ ∈ Subgroup.zpowers ⁅a, b⁆ := fun g => by
      have h1 := commutatorElement_mem_zpowers hclass h hba g
      rwa [← commutatorElement_inv a b, Subgroup.zpowers_inv] at h1
    -- an element not commuting with `a` or with `b`
    have key : ∀ u v w : G, ¬Commute u w → ⁅w, u⁆ ∈ Subgroup.zpowers ⁅a, b⁆ →
        ⁅u, v⁆ ∈ Subgroup.zpowers ⁅a, b⁆ := fun u v w huw hwu => by
      have h1 := commutatorElement_mem_zpowers hclass h huw v
      have h2 : Subgroup.zpowers ⁅u, w⁆ ≤ Subgroup.zpowers ⁅a, b⁆ := by
        rw [Subgroup.zpowers_le, ← commutatorElement_inv w u]
        exact inv_mem hwu
      exact h2 h1
    intro u _ v _
    by_cases hua : Commute u a
    · by_cases hub : Commute u b
      · have h1 : ¬Commute (u * a) b := fun h' => hab <| by
          have h2 : u * (a * b) = u * (b * a) := by
            rw [← mul_assoc, h'.eq, ← mul_assoc, ← hub.eq, mul_assoc]
          exact mul_left_cancel h2
        have h2 := key (u * a) v b h1 (hb _)
        rw [commutatorElement_mul_left_of_mem_center u a v (hz a v)] at h2
        have h3 := mul_mem h2 (inv_mem (ha v))
        rwa [mul_inv_cancel_right] at h3
      · exact key u v b hub (hb u)
    · exact key u v a hua (ha u)
  · refine ⟨1, ?_⟩
    rw [commutator_def, Subgroup.commutator_le]
    intro u _ v _
    have : Commute u v := by
      by_contra h'
      exact hex ⟨u, v, h'⟩
    rw [commutatorElement_eq_one_iff_commute.mpr this]
    exact one_mem _

/-- A subgroup of a group of prime order `p` is cyclic; used when `commutator G ≤ center G` and
`|center G| = p`. -/
theorem isCyclic_commutator_of_card_center {p : ℕ} [Fact p.Prime] [Finite G]
    (hclass : commutator G ≤ Subgroup.center G) (h : Nat.card (Subgroup.center G) = p) :
    IsCyclic (commutator G) := by
  have : IsCyclic (Subgroup.center G) := isCyclic_of_prime_card h
  exact isCyclic_of_injective (Subgroup.inclusion hclass) (Subgroup.inclusion_injective hclass)

/-- The centre of a group of order `p ^ (n + 1)` has order `p ^ (k + 1)` for some `k ≤ n`. -/
theorem exists_card_center_eq {p n : ℕ} [Fact p.Prime] [Finite G] (hcard : Nat.card G = p ^ (n + 1)) :
    ∃ k ≤ n, Nat.card (Subgroup.center G) = p ^ (k + 1) ∧
      (Subgroup.center G).index = p ^ (n - k) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk, hc⟩ := IsPGroup.card_center_eq_prime_pow hcard n.succ_pos
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hmul := (Subgroup.center G).card_mul_index
  rw [hc, hcard] at hmul
  have hle : k + 1 ≤ n + 1 :=
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (Dvd.intro _ hmul)
  refine ⟨k, by omega, hc, ?_⟩
  have h2 : p ^ (n + 1) = p ^ (k + 1) * p ^ (n - k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h2] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul

/-- A group of order `p ^ 3` has class at most two. -/
theorem commutator_le_center_of_card_prime_cube {p : ℕ} [Fact p.Prime] [Finite G]
    (hcard : Nat.card G = p ^ 3) : commutator G ≤ Subgroup.center G := by
  obtain ⟨k, hk, -, hidx⟩ := exists_card_center_eq (n := 2) hcard
  exact commutator_le_center_of_index_center_dvd (p := p) (hidx ▸ pow_dvd_pow p (by omega))

/-- The commutator subgroup of a group of order `p ^ 3` is cyclic. -/
theorem isCyclic_commutator_of_card_prime_cube {p : ℕ} [Fact p.Prime] [Finite G]
    (hcard : Nat.card G = p ^ 3) : IsCyclic (commutator G) := by
  obtain ⟨k, hk, -, hidx⟩ := exists_card_center_eq (n := 2) hcard
  exact isCyclic_commutator_of_index_center_dvd (p := p) (hidx ▸ pow_dvd_pow p (by omega))

/-- The commutator subgroup of a group of order `p ^ 4` and class at most two is cyclic
(paper, Corollary 3.2). -/
theorem isCyclic_commutator_of_card_prime_pow_four {p : ℕ} [Fact p.Prime] [Finite G]
    (hcard : Nat.card G = p ^ 4) (hclass : commutator G ≤ Subgroup.center G) :
    IsCyclic (commutator G) := by
  obtain ⟨k, hk, hcen, hidx⟩ := exists_card_center_eq (n := 3) hcard
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact isCyclic_commutator_of_card_center hclass (by simpa using hcen)
  · exact isCyclic_commutator_of_index_center_dvd (p := p) (hidx ▸ pow_dvd_pow p (by omega))

end FairTraversal
