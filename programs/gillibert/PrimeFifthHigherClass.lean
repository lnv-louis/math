import Mathlib

/-!
# Index lifts at order p⁵

The sparse-cycle bound and the finite differences used to produce a
constant nonzero drift from freely adjustable inside blocks.
-/

namespace Gillibert.PrimeFifthHigherClass

theorem sparse_bound {p : ℚ} (hp : 3 ≤ p) :
    1 / p + 1 / p ^ 2 + 1 / p ^ 3 + 1 / p ^ 4 < 2 / (p + 1) := by
  have hp0 : 0 < p := by linarith
  have hm : 0 < p - 1 := by linarith
  have ha : 0 < p + 1 := by positivity
  calc
    _ < 1 / (p - 1) := by
      apply (lt_div_iff₀ hm).2
      have he : (1 / p + 1 / p ^ 2 + 1 / p ^ 3 + 1 / p ^ 4) * (p - 1) =
          1 - 1 / p ^ 4 := by
        field_simp
        ring
      rw [he]
      have : 0 < 1 / p ^ 4 := by positivity
      linarith
    _ ≤ 2 / (p + 1) := by
      apply (div_le_div_iff₀ hm ha).2
      linarith

section FiniteDifference

variable {R : Type*} [CommRing R]

def profilePolynomial (a b c t : R) : R := a * t + b * t ^ 2 + c * t ^ 3

theorem linear_shift (a t : R) :
    profilePolynomial a 0 0 (t + 1) - profilePolynomial a 0 0 t = a := by
  unfold profilePolynomial
  ring

theorem quadratic_shift (a b t : R) :
    profilePolynomial a b 0 (t + 2) - 2 * profilePolynomial a b 0 (t + 1) +
      profilePolynomial a b 0 t = 2 * b := by
  unfold profilePolynomial
  ring

theorem cubic_shift (a b c t : R) :
    profilePolynomial a b c (t + 3) - 3 * profilePolynomial a b c (t + 2) +
      3 * profilePolynomial a b c (t + 1) - profilePolynomial a b c t = 6 * c := by
  unfold profilePolynomial
  ring

end FiniteDifference

theorem nonzero_constant_drift {F : Type*} [Field F] (base effect : F) (h : effect ≠ 0) :
    ∃ adjustment : F, base + adjustment * effect = 1 := by
  refine ⟨(1 - base) / effect, ?_⟩
  rw [div_mul_cancel₀ _ h]
  ring

section TwoSweeps

variable {F : Type*} [Field F]

theorem two_sweep_offsets (base stride splice : F × F)
    (h : Function.Bijective (fun xy : F × F => xy.1 • stride + xy.2 • splice))
    (moveRow : F → F) :
    Function.Bijective (fun xy : F × F => base + (xy.1 • stride +
      (xy.2 + moveRow xy.1) • splice)) := by
  let shift : F × F ≃ F × F :=
    { toFun := fun xy => (xy.1, xy.2 + moveRow xy.1)
      invFun := fun xy => (xy.1, xy.2 - moveRow xy.1)
      left_inv := by rintro ⟨x, y⟩; simp
      right_inv := by rintro ⟨x, y⟩; simp }
  change Function.Bijective
    ((Equiv.addLeft base) ∘ (fun xy : F × F => xy.1 • stride + xy.2 • splice) ∘ shift)
  exact (Equiv.addLeft base).bijective.comp (h.comp shift.bijective)

end TwoSweeps

def goodTwoFlips {n : ℕ} [Fact n.Prime] (twist sign t : ZMod n) : Prop :=
  (sign = 1 ∨ sign = -1) ∧ t ≠ 1 / 2 ∧ t ≠ -(1 / 2) ∧
    ∀ x : ZMod n, x ^ 2 ≠ (t ^ 2 + 1 / 4 - sign * twist) / 2

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem two_flips_five : ∀ τ : ZMod 5, ∃ sign t : ZMod 5, goodTwoFlips τ sign t := by
  unfold goodTwoFlips
  decide +kernel

theorem two_flips_seven : ∀ τ : ZMod 7, ∃ sign t : ZMod 7, goodTwoFlips τ sign t := by
  unfold goodTwoFlips
  decide +kernel

#print axioms sparse_bound
#print axioms linear_shift
#print axioms quadratic_shift
#print axioms cubic_shift
#print axioms nonzero_constant_drift
#print axioms two_sweep_offsets
#print axioms two_flips_five
#print axioms two_flips_seven

end Gillibert.PrimeFifthHigherClass
