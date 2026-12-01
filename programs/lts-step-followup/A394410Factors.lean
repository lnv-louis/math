import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# Reciprocal factor tests for OEIS A394410

For odd `p`, a divisor of `p^p + 1` of the form `q = 1 + c * p`
also divides `c^p - 1`. Quadratic reciprocity then excludes
`c = 4 * s^2` with odd `s` when `q` is prime.
-/

namespace A394410

/-- For `q = 1 + c*p`, the residues of `c` and `p` multiply to `-1`. -/
theorem numerator_dvd_iff {p c q : ℕ} (hp : Odd p) (hq : q = c * p + 1) :
    q ∣ p ^ p + 1 ↔ (c : ZMod q) ^ p = 1 := by
  have hcast : (c : ZMod q) * p + 1 = 0 := by
    simpa using congrArg (fun x : ℕ ↦ (x : ZMod q)) hq.symm
  have hmul : (c : ZMod q) ^ p * (p : ZMod q) ^ p = -1 := by
    rw [← mul_pow, eq_neg_of_add_eq_zero_left hcast, hp.neg_one_pow]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
    ← eq_neg_iff_add_eq_zero]
  constructor
  · intro he
    rw [he, mul_neg_one, neg_inj] at hmul
    exact hmul
  · intro he
    simpa only [he, one_mul] using hmul

/-- For prime `q > p + 1`, the reciprocal test also detects divisibility of the quotient. -/
theorem quotient_dvd_iff {p c q : ℕ} (hp : Odd p) (hq : q.Prime)
    (hlarge : p + 1 < q) (heq : q = c * p + 1) :
    q ∣ (p ^ p + 1) / (p + 1) ↔ (c : ZMod q) ^ p = 1 := by
  have hden : p + 1 ∣ p ^ p + 1 := by
    simpa only [one_pow] using hp.nat_add_dvd_pow_add_pow (x := p) (y := 1)
  rw [← numerator_dvd_iff hp heq]
  refine ⟨fun hd ↦ hd.trans (Nat.div_dvd_of_dvd hden), fun hd ↦ ?_⟩
  have hn : ¬ q ∣ p + 1 := fun h ↦ (Nat.le_of_dvd (Nat.succ_pos p) h).not_gt hlarge
  rw [← Nat.div_mul_cancel hden, hq.dvd_mul, or_iff_left hn] at hd
  exact hd

/-- No prime of the form `4*s²*p + 1` with `s` odd divides the numerator. -/
theorem odd_square_multiplier {p s q : ℕ} (hp : Odd p) (hs : Odd s)
    (hq : q.Prime) (heq : q = 4 * s ^ 2 * p + 1) :
    ¬ q ∣ p ^ p + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have heq' : q = 4 * (s ^ 2 * p) + 1 := by simpa only [mul_assoc] using heq
  have hodd : (s ^ 2 * p) % 2 = 1 := Nat.odd_iff.mp ((hs.pow).mul hp)
  have hq4 : q % 4 = 1 := by omega
  have hq8 : q % 8 = 5 := by omega
  have hq2 : 2 < q := by omega
  have hhalf : q / 2 = 2 * (s ^ 2 * p) := by omega
  have hmod : (q : ℤ) % (s : ℤ) = 1 % (s : ℤ) := by
    have hcast : (q : ℤ) = (4 * (s : ℤ) * p) * s + 1 := by
      push_cast [heq]
      ring
    rw [hcast]
    exact Int.mul_modulus_add_modEq_iff.mpr Int.ModEq.rfl
  have hlegs : legendreSym q (s : ℤ) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.quadratic_reciprocity_one_mod_four' hs hq4]
    exact (jacobiSym.mod_left' hmod).trans (jacobiSym.one_left _)
  have hleg2 : legendreSym q 2 = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    simp [ZMod.exists_sq_eq_two_iff hq2.ne', hq8]
  have heuler := legendreSym.eq_pow q (2 * (s : ℤ))
  rw [legendreSym.mul, hlegs, hleg2, mul_one] at heuler
  push_cast at heuler
  intro hd
  have hpow := (numerator_dvd_iff hp heq).mp hd
  have hpow' : (((2 : ZMod q) * s) ^ 2) ^ p = 1 := by
    push_cast at hpow
    simpa only [mul_pow, show (2 : ZMod q) ^ 2 = 4 by norm_num] using hpow
  rw [hhalf, show 2 * (s ^ 2 * p) = (2 * p) * s ^ 2 by ring,
    pow_mul, pow_mul ((2 : ZMod q) * s) 2 p, hpow', one_pow] at heuler
  have hz : (2 : ZMod q) = 0 := by linear_combination -heuler
  exact (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp hz)).not_gt hq2

theorem odd_square_not_factor {p s q : ℕ} (hp : Odd p) (hs : Odd s)
    (hq : q.Prime) (heq : q = 4 * s ^ 2 * p + 1) :
    ¬ q ∣ (p ^ p + 1) / (p + 1) := by
  have hden : p + 1 ∣ p ^ p + 1 := by
    simpa only [one_pow] using hp.nat_add_dvd_pow_add_pow (x := p) (y := 1)
  exact fun hd ↦ odd_square_multiplier hp hs hq heq (hd.trans (Nat.div_dvd_of_dvd hden))

/-- The restriction cannot be strengthened to all odd multipliers of `4p`,
even for a prime base congruent to one modulo eight. -/
theorem odd_multiplier_example :
    Nat.Prime 137 ∧ 137 % 8 = 1 ∧ Odd 249 ∧ Nat.Prime 136453 ∧
    136453 = 4 * 249 * 137 + 1 ∧ 136453 ∣ (137 ^ 137 + 1) / (137 + 1) := by
  have hq : Nat.Prime 136453 := by norm_num
  refine ⟨by norm_num, by decide, ⟨124, rfl⟩, hq, rfl, ?_⟩
  apply (quotient_dvd_iff (p := 137) (c := 4 * 249) ⟨68, rfl⟩ hq (by decide) rfl).mpr
  reduce_mod_char

end A394410
