import Mathlib

/-!
# Rank-two drift lifts in class two (G25)

Formalizes the algebraic and combinatorial ingredients extending G21's
prefix-saturating lifts to every class-at-most-two odd `p`-group of order `p⁶`
(and `p⁷`, and arbitrary order with `|G'| ≤ p²`):

- Property (E) on `H` yields a basis `(e₁, e₂)` of `W ≅ F_p²` with
  `e₂ + e₁, e₂ - e₁ ∈ B(Δ(π))`.
- The generalized untwisted coarse cycle `(X^(p-1) Y)^q` is bijective on
  `ZMod q × ZMod p` for every odd prime `p` and `q = p^a` (`a ≥ 1`),
  replacing the naive `p`-round formula which fails to close at `q = p²`.
- Summation by parts gives the cycle drift `Γ = c_q t₁ + ∑ I_k σ_k`.
- Flipping `p` signs (`p - 1` at phase `0`, `1` at phase `1`) guarantees
  `∑ σ_k = 0` and `Γ ≠ 0`, yielding a bijection on all `q p²` cosets and
  preserving Property (E) via the nonzero final phase `-η_last`.
-/

namespace Gillibert.PrimeSixthClassTwo

section BasisPair

/-- Property (E) for a surjective homomorphism into `F_p²` (`p` odd) supplies a
basis `(e₁, e₂)` such that both `e₂ + e₁` and `e₂ - e₁` lie in `S`. -/
theorem exists_basis_pair_of_spanning {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2)
    (S : Set (ZMod p × ZMod p))
    (hE : ∀ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) → ∃ w ∈ S, a * w.1 + b * w.2 ≠ 0) :
    ∃ e₁ e₂ : ZMod p × ZMod p,
      e₁.1 * e₂.2 - e₁.2 * e₂.1 ≠ 0 ∧ (e₂ + e₁) ∈ S ∧ (e₂ - e₁) ∈ S := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hpge : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    exact hp (le_antisymm hp2 hpge)
  obtain ⟨w₁, hw₁S, hw₁⟩ := hE 1 0 (Or.inl one_ne_zero)
  have hx₁ : w₁.1 ≠ 0 := by simpa using hw₁
  obtain ⟨w₂, hw₂S, hw₂⟩ := hE (-w₁.2) w₁.1 (Or.inr hx₁)
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  have h2inv : 2 * inv2 = 1 := mul_inv_cancel₀ h2
  refine ⟨(inv2 * (w₁.1 - w₂.1), inv2 * (w₁.2 - w₂.2)),
          (inv2 * (w₁.1 + w₂.1), inv2 * (w₁.2 + w₂.2)), ?_, ?_, ?_⟩
  · have hdet :
        inv2 * (w₁.1 - w₂.1) * (inv2 * (w₁.2 + w₂.2)) -
        inv2 * (w₁.2 - w₂.2) * (inv2 * (w₁.1 + w₂.1)) =
        inv2 * (-w₁.2 * w₂.1 + w₁.1 * w₂.2) := by
      have h1 : (2 : ZMod p) * (inv2 * inv2) = inv2 := by
        calc (2 : ZMod p) * (inv2 * inv2) = (2 * inv2) * inv2 := by ring
          _ = inv2 := by rw [h2inv, one_mul]
      linear_combination (w₁.1 * w₂.2 - w₁.2 * w₂.1) * h1
    rw [hdet]
    exact mul_ne_zero (inv_ne_zero h2) hw₂
  · have hadd :
        (inv2 * (w₁.1 + w₂.1), inv2 * (w₁.2 + w₂.2)) +
        (inv2 * (w₁.1 - w₂.1), inv2 * (w₁.2 - w₂.2)) = w₁ := by
      ext
      · dsimp only [Prod.fst_add]
        linear_combination w₁.1 * h2inv
      · dsimp only [Prod.snd_add]
        linear_combination w₁.2 * h2inv
    simpa [hadd] using hw₁S
  · have hsub :
        (inv2 * (w₁.1 + w₂.1), inv2 * (w₁.2 + w₂.2)) -
        (inv2 * (w₁.1 - w₂.1), inv2 * (w₁.2 - w₂.2)) = w₂ := by
      ext
      · dsimp only [Prod.fst_sub]
        linear_combination w₂.1 * h2inv
      · dsimp only [Prod.snd_sub]
        linear_combination w₂.2 * h2inv
    simpa [hsub] using hw₂S

end BasisPair

section CoarseCycle

/-- The explicit coarse cycle `(X^(p-1) Y)^q` visits every coset of
`ZMod (p^a) × ZMod p` once for every odd prime `p` and `a ≥ 1`. -/
theorem coarseCycle_bijective (p a : ℕ) [Fact (Nat.Prime p)] (hp : p ≠ 2) (ha : 1 ≤ a) :
    Function.Bijective
      (fun u : Fin (p ^ a) × Fin p =>
        (((u.1.val * (p - 2) + u.2.val : ℕ) : ZMod (p ^ a)),
         (-(u.1.val : ZMod p)))) := by
  have hprime : Nat.Prime p := Fact.out
  have hpa_pos : 0 < p ^ a := pow_pos hprime.pos a
  have : NeZero (p ^ a) := ⟨Nat.ne_of_gt hpa_pos⟩
  have : NeZero p := ⟨hprime.ne_zero⟩
  have hcard : Fintype.card (Fin (p ^ a) × Fin p) = Fintype.card (ZMod (p ^ a) × ZMod p) := by
    simp [ZMod.card]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard⟩
  rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
  have h1 : ((m₁.val * (p - 2) + r₁.val : ℕ) : ZMod (p ^ a)) =
      ((m₂.val * (p - 2) + r₂.val : ℕ) : ZMod (p ^ a)) := congrArg Prod.fst h
  have h2 : (-(m₁.val : ZMod p)) = (-(m₂.val : ZMod p)) := congrArg Prod.snd h
  have hm_mod : (m₁.val : ZMod p) = (m₂.val : ZMod p) := neg_inj.mp h2
  have hp_dvd_pa : p ∣ p ^ a := dvd_pow_self p (by omega)
  have h1_mod_p : ((m₁.val * (p - 2) + r₁.val : ℕ) : ZMod p) =
      ((m₂.val * (p - 2) + r₂.val : ℕ) : ZMod p) := by
    have := congrArg (ZMod.castHom hp_dvd_pa (ZMod p)) h1
    rwa [map_natCast, map_natCast] at this
  have hr_mod : (r₁.val : ZMod p) = (r₂.val : ZMod p) := by
    push_cast at h1_mod_p
    rw [hm_mod] at h1_mod_p
    exact add_left_cancel h1_mod_p
  have hr_eq : r₁ = r₂ := by
    apply Fin.ext
    have hmod : r₁.val % p = r₂.val % p := (ZMod.natCast_eq_natCast_iff' r₁.val r₂.val p).mp hr_mod
    rw [Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hmod
    exact hmod
  subst hr_eq
  have hmul : ((m₁.val : ZMod (p ^ a)) * ((p - 2 : ℕ) : ZMod (p ^ a))) =
      ((m₂.val : ZMod (p ^ a)) * ((p - 2 : ℕ) : ZMod (p ^ a))) := by
    push_cast at h1
    exact add_right_cancel h1
  have hp3 : 3 ≤ p := by
    have := hprime.two_le
    omega
  have hcop_p : Nat.Coprime (p - 2) p := by
    rw [Nat.coprime_comm]
    refine hprime.coprime_iff_not_dvd.mpr fun hd => ?_
    have hle : p ≤ p - 2 := Nat.le_of_dvd (by omega) hd
    omega
  have hcop : Nat.Coprime (p - 2) (p ^ a) := hcop_p.pow_right a
  have hunit : IsUnit (((p - 2 : ℕ) : ZMod (p ^ a))) := (ZMod.isUnit_iff_coprime (p - 2) (p ^ a)).mpr hcop
  have hm_eq_zmod : (m₁.val : ZMod (p ^ a)) = (m₂.val : ZMod (p ^ a)) :=
    hunit.mul_left_inj.mp hmul
  have hm_eq : m₁ = m₂ := by
    apply Fin.ext
    have hmod : m₁.val % (p ^ a) = m₂.val % (p ^ a) :=
      (ZMod.natCast_eq_natCast_iff' m₁.val m₂.val (p ^ a)).mp hm_eq_zmod
    rw [Nat.mod_eq_of_lt m₁.isLt, Nat.mod_eq_of_lt m₂.isLt] at hmod
    exact hmod
  exact Prod.ext hm_eq rfl

/-- Graveyard check: the naive `p`-round formula `p(p² - 1)X + pY` has phase
`p(p² - 2) ≡ -2p (mod p²)`, which does not close in `ZMod (p²)` for any odd prime `p`. -/
theorem naive_p2_nonclosure (p : ℕ) [Fact (Nat.Prime p)] (hp : p ≠ 2) :
    ((p * (p ^ 2 - 2) : ℕ) : ZMod (p ^ 2)) ≠ 0 := by
  have hprime : Nat.Prime p := Fact.out
  have hp3 : 3 ≤ p := by have := hprime.two_le; omega
  intro h
  have hdvd : p * p ∣ p * (p ^ 2 - 2) := by
    rw [← sq]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h
  have hdvd' : p ∣ p ^ 2 - 2 := (mul_dvd_mul_iff_left hprime.ne_zero).mp hdvd
  have hdvd2 : p ∣ 2 := by
    have hsum : (p ^ 2 - 2) + 2 = p ^ 2 := Nat.sub_add_cancel (by nlinarith)
    have hpsq : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
    rw [← hsum] at hpsq
    exact (Nat.dvd_add_right hdvd').mp hpsq
  exact hp (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd2) hprime.two_le)

end CoarseCycle

section Drift

variable {R : Type*} [CommRing R]

/-- Prefix sum strictly before index `k`. -/
def prefixBefore {L : ℕ} (f : Fin L → R) (k : Fin L) : R :=
  ∑ j : Fin L, if j < k then f j else 0

/-- Prefix sum up to and including index `k`. -/
def prefixTo {L : ℕ} (f : Fin L → R) (k : Fin L) : R :=
  ∑ j : Fin L, if j ≤ k then f j else 0

/-- Summation by parts for the cycle drift when `∑ η_m = 0`. -/
theorem drift_sum_by_parts {L : ℕ} (η σ : Fin L → R) (hη : ∑ m : Fin L, η m = 0) :
    -(∑ m : Fin L, η m * prefixTo σ m) = ∑ k : Fin L, prefixBefore η k * σ k := by
  have h1 : ∑ m : Fin L, η m * prefixTo σ m =
      ∑ k : Fin L, (∑ m : Fin L, if k ≤ m then η m else 0) * σ k := by
    simp_rw [prefixTo, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [h1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsplit : (∑ m : Fin L, if m < k then η m else 0) +
      (∑ m : Fin L, if k ≤ m then η m else 0) = ∑ m : Fin L, η m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmk : m < k
    · have hnot : ¬ k ≤ m := not_le.mpr hmk
      simp [hmk, hnot]
    · have hle : k ≤ m := not_lt.mp hmk
      simp [hmk, hle]
  rw [hη] at hsplit
  have htail : -(∑ m : Fin L, if k ≤ m then η m else 0) = prefixBefore η k := by
    unfold prefixBefore
    linear_combination -hsplit
  rw [← neg_mul, htail]

/-- Existence of signs `σ_k ∈ {1, -1}` with zero sum and nonzero drift `C₀ + ∑ I_k σ_k ≠ 0`,
given `p - 1` indices of phase `0` and `1` index of phase `1`. -/
theorem exists_nonzero_drift_signs {p L : ℕ} [Fact (Nat.Prime p)] (hp : p ≠ 2)
    (hL : (L : ZMod p) = 0) (I : Fin L → ZMod p) (C₀ : ZMod p)
    (A : Finset (Fin L)) (k₁ : Fin L)
    (hA_card : A.card = p - 1)
    (hA_zero : ∀ k ∈ A, I k = 0)
    (hk₁ : I k₁ = 1) :
    ∃ σ : Fin L → ZMod p,
      (∀ k, σ k = 1 ∨ σ k = -1) ∧
      (∑ k : Fin L, σ k = 0) ∧
      C₀ + ∑ k : Fin L, I k * σ k ≠ 0 := by
  have hprime : Nat.Prime p := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hprime.two_le)
  by_cases hbase : C₀ + ∑ k : Fin L, I k * (1 : ZMod p) ≠ 0
  · refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_, hbase⟩
    simpa using hL
  · push Not at hbase
    have hk₁_not_A : k₁ ∉ A := by
      intro hmem
      have h0 : I k₁ = 0 := hA_zero k₁ hmem
      rw [hk₁] at h0
      exact one_ne_zero h0
    let F : Finset (Fin L) := insert k₁ A
    have hF_card : F.card = p := by
      rw [Finset.card_insert_of_notMem hk₁_not_A, hA_card]
      have := hprime.one_lt
      omega
    let σ : Fin L → ZMod p := fun k => if k ∈ F then -1 else 1
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k ∈ F <;> simp [σ, hk]
    · have hsum : ∑ k : Fin L, σ k = (L : ZMod p) - 2 * (F.card : ZMod p) := by
        have hstep : ∀ k : Fin L, σ k = 1 - if k ∈ F then (2 : ZMod p) else 0 := by
          intro k
          by_cases hk : k ∈ F
          · simp [σ, hk]; ring
          · simp [σ, hk]
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [Finset.univ_inter, nsmul_eq_mul, mul_comm]
      rw [hsum, hL, hF_card]
      simp
    · have hdiff : ∑ k : Fin L, I k * σ k =
          (∑ k : Fin L, I k * (1 : ZMod p)) - 2 * ∑ k ∈ F, I k := by
        have hstep : ∀ k : Fin L, I k * σ k = I k * 1 - if k ∈ F then 2 * I k else 0 := by
          intro k
          by_cases hk : k ∈ F
          · simp [σ, hk]; ring
          · simp [σ, hk]
        simp_rw [hstep, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp
      have hF_sum : ∑ k ∈ F, I k = 1 := by
        rw [Finset.sum_insert hk₁_not_A, hk₁]
        have hA_sum : ∑ k ∈ A, I k = 0 := Finset.sum_eq_zero hA_zero
        rw [hA_sum, add_zero]
      rw [hdiff, hF_sum, mul_one]
      have hval : C₀ + ((∑ k : Fin L, I k * (1 : ZMod p)) - 2) = -2 := by
        linear_combination hbase
      rw [hval]
      exact neg_ne_zero.mpr h2

/-- Repeating a bijective coarse cycle `p` times with constant nonzero drift `Γ`
in the extra coordinate visits every coset once. -/
theorem drift_bijective {p : ℕ} [Fact (Nat.Prime p)] {α β : Type*}
    {coarse : α → β} (hcoarse : Function.Bijective coarse)
    (base : α → ZMod p) (Γ : ZMod p) (hΓ : Γ ≠ 0) :
    Function.Bijective (fun u : ZMod p × α => (coarse u.2, base u.2 + u.1 * Γ)) := by
  constructor
  · rintro ⟨r₁, a₁⟩ ⟨r₂, a₂⟩ h
    have ha : a₁ = a₂ := hcoarse.1 (congrArg Prod.fst h)
    subst ha
    have hr : base a₁ + r₁ * Γ = base a₁ + r₂ * Γ := congrArg Prod.snd h
    have hmul : r₁ * Γ = r₂ * Γ := add_left_cancel hr
    exact Prod.ext (mul_right_cancel₀ hΓ hmul) rfl
  · rintro ⟨b, z⟩
    obtain ⟨a, rfl⟩ := hcoarse.2 b
    refine ⟨((z - base a) * Γ⁻¹, a), ?_⟩
    simp [mul_assoc, inv_mul_cancel₀ hΓ]

/-- Omitting the last join of `p` repeats of a closed coarse cycle leaves a
nonzero `c`-exponent modulo `p`, preserving Property (E). -/
theorem final_phase_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (I_cycle η_last : ZMod p)
    (hη : η_last = 1 ∨ η_last = -1) :
    (p : ZMod p) * I_cycle - η_last ≠ 0 := by
  simp only [CharP.cast_eq_zero, zero_mul, zero_sub, neg_ne_zero]
  rcases hη with rfl | rfl
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

end Drift

section ExponentBounds

/-- At order at most `p⁶`, every relative defect `W` has `|W| ≤ p²` (hence cyclic or `C_p²`). -/
theorem defect_bound_p6 {a h w : ℕ} (ha : 1 ≤ a) (hh : w ≤ h) (htot : a + h + w ≤ 6) :
    w ≤ 2 := by
  omega

/-- At order at most `p⁷`, every relative defect `W` has `|W| ≤ p³`;
equality forces `q = p`, `|H| = p³`, `|W| = p³`. -/
theorem defect_bound_p7 {a h w : ℕ} (ha : 1 ≤ a) (hh : w ≤ h) (htot : a + h + w ≤ 7) :
    w ≤ 2 ∨ (a = 1 ∧ h = 3 ∧ w = 3) := by
  omega

/-- A noncyclic defect of exponent at least `p²` forces `q ≥ p²` and `|H| ≥ |W| ≥ p³`,
so it cannot occur below order `p⁸`. -/
theorem non_elem_defect_lower_bound {a h w : ℕ} (ha : 2 ≤ a) (hw : 3 ≤ w) (hh : w ≤ h) :
    8 ≤ a + h + w := by
  omega

end ExponentBounds

end Gillibert.PrimeSixthClassTwo
