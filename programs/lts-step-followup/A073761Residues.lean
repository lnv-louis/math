import Mathlib

/-!
# A073761: digits of `1/p` as remainders modulo ten

The definitions `per` and `Equi` are copied verbatim from the Left to Solve statement
`statements/oeis-a073761.lean`. For a prime `p` with `10 ∣ per p` we have `p % 10 = 1`.
The digit `⌊10^(k+1)/p⌋ mod 10` is `⌊10 r / p⌋` for `r = 10^k mod p`, and it is congruent to
`-(10^(k+1) mod p)` modulo ten. Hence `Equi p` holds exactly when the remainders `10^k mod p`,
`1 ≤ k ≤ per p`, are equidistributed modulo ten.
-/

namespace A073761

noncomputable def per (p : ℕ) : ℕ := orderOf (10 : ZMod p)

noncomputable def Equi (p : ℕ) : Prop :=
  ∀ d : ℕ, d < 10 →
    10 * ((Finset.Icc 1 (per p)).filter fun k => 10 ^ k / p % 10 = d).card = per p

/-- The `(k+1)`-st digit is `⌊10 r / p⌋` for the remainder `r = 10^k mod p`. -/
theorem digit_succ (p k : ℕ) (hp : 0 < p) :
    10 ^ (k + 1) / p % 10 = 10 * (10 ^ k % p) / p := by
  have hsplit : 10 ^ (k + 1) = 10 * (10 ^ k % p) + p * (10 * (10 ^ k / p)) := by
    have := Nat.mod_add_div (10 ^ k) p
    rw [pow_succ]
    nlinarith [this]
  have hlt : 10 * (10 ^ k % p) / p < 10 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    have := Nat.mod_lt (10 ^ k) hp
    omega
  rw [hsplit, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- If `p ≡ 1 (mod 10)`, each digit is minus the next remainder, modulo ten. -/
theorem digit_eq_neg_rem (p n : ℕ) (hp : p % 10 = 1) (hn : n % 10 = 0) :
    n / p % 10 = (10 - n % p % 10) % 10 := by
  have h := Nat.div_add_mod n p
  have h1 : (p * (n / p)) % 10 = (n / p) % 10 := by
    rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod]
  omega

theorem mod_ten_of_dvd_per (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10)
    (hd : 10 ∣ per p) : p % 10 = 1 := by
  have := Fact.mk hp
  have h10 : (10 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 10 := by
      have := (ZMod.natCast_eq_zero_iff 10 p).1 (by exact_mod_cast h)
      exact this
    have := Nat.Coprime.eq_one_of_dvd hc this
    exact hp.one_lt.ne' this
  have hdiv : per p ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h10
  have h2 := hp.two_le
  have : 10 ∣ p - 1 := dvd_trans hd hdiv
  omega

/-- Under `p ≡ 1 (mod 10)`, `Equi p` is equidistribution of the remainders modulo ten. -/
theorem equi_iff_rem (p : ℕ) (hp : p % 10 = 1) :
    Equi p ↔ ∀ a : ℕ, a < 10 →
      10 * ((Finset.Icc 1 (per p)).filter fun k => 10 ^ k % p % 10 = a).card = per p := by
  have key : ∀ d, d < 10 →
      ((Finset.Icc 1 (per p)).filter fun k => 10 ^ k / p % 10 = d) =
      ((Finset.Icc 1 (per p)).filter fun k => 10 ^ k % p % 10 = (10 - d) % 10) := by
    intro d hd
    ext k
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hk, h⟩ <;> refine ⟨hk, ?_⟩
    all_goals
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      have hn : 10 ^ k % 10 = 0 := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
        rw [pow_add, pow_one, Nat.mul_mod_right]
      rw [digit_eq_neg_rem p _ hp hn] at *
      have := Nat.mod_lt (10 ^ k % p) (by norm_num : 0 < 10)
      omega
  constructor
  · intro h a ha
    have := h ((10 - a) % 10) (Nat.mod_lt _ (by norm_num))
    rw [key _ (Nat.mod_lt _ (by norm_num))] at this
    have e : (10 - (10 - a) % 10) % 10 = a := by omega
    rwa [e] at this
  · intro h d hd
    rw [key d hd]
    exact h _ (Nat.mod_lt _ (by norm_num))

/-- The digit form used by the search: the digits of the period are `⌊10 r / p⌋` over the
remainders `r = 10^k mod p`, `0 ≤ k < per p`. -/
theorem equi_iff_scaled_rem (p : ℕ) (hp : 0 < p) :
    Equi p ↔ ∀ d : ℕ, d < 10 →
      10 * ((Finset.range (per p)).filter fun k => 10 * (10 ^ k % p) / p = d).card = per p := by
  have key : ∀ d, ((Finset.Icc 1 (per p)).filter fun k => 10 ^ k / p % 10 = d).card =
      ((Finset.range (per p)).filter fun k => 10 * (10 ^ k % p) / p = d).card := by
    intro d
    refine Finset.card_bij (fun k _ => k - 1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hk
      refine ⟨by omega, ?_⟩
      rw [← digit_succ p _ hp, Nat.sub_add_cancel h1]
      exact h3
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨k + 1, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by rw [digit_succ p _ hp]; exact hk.2⟩
  unfold Equi
  simp only [key]

end A073761

#print axioms A073761.equi_iff_rem
#print axioms A073761.equi_iff_scaled_rem
#print axioms A073761.mod_ten_of_dvd_per
