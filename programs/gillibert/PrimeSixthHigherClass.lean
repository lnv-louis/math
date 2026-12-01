import Mathlib

/-! Arithmetic and a periodic-word obstruction for higher-class coset sweeps. -/

namespace Gillibert.PrimeSixthHigherClass

theorem cubic_shift {R : Type*} [CommRing R] (a b c d t : R) :
    let f := fun x : R => a * x ^ 3 + b * x ^ 2 + c * x + d;
    -f t + 3 * f (t + 1) - 3 * f (t + 2) + f (t + 3) = 6 * a := by
  dsimp
  ring

/-- The two signs of the second color give endpoints in any prescribed
fiber of `linear`; their difference is independent of the fiber. -/
theorem linear_fiber_swaps {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (linear : V →ₗ[F] F) (a b : V) (ha : linear a ≠ 0) (u : F) :
    let v := b - (linear b / linear a) • a
    let pos := b + ((u - linear b) / linear a) • a
    let neg := -b + ((u + linear b) / linear a) • a
    linear v = 0 ∧ linear pos = u ∧ linear neg = u ∧ pos - neg = (2 : F) • v := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [div_mul_cancel₀ _ ha]
  · simp [div_mul_cancel₀ _ ha]
  · simp [div_mul_cancel₀ _ ha]
  · module

/-- The characteristic-five exceptional quadratic sweep ends in a nonzero phase. -/
theorem exceptional_final_phase :
    (([0, 0, 0, 0, 2, 0, 0, 0, 3, 3, 1, 0, 1, 1, 1, 3, 1, 2, 0, 2, 3, 0, 2, 1]
      : List ℕ).map fun j => (if j % 2 = 0 then 1 else -1 : ZMod 5)).sum = 4 := by
  decide

/-- A repeated word with `m` prefix positions and return element of order dividing
`r` can visit at most `r * m` distinct cosets. -/
theorem periodic_starts_bound {G C : Type*} [Group G]
    (project : G → C) (g : G) (r m n : ℕ) (hr : 0 < r) (hm : 0 < m)
    (hpow : g ^ r = 1) (partialProduct : Fin m → G)
    (hinj : Function.Injective fun i : Fin n =>
      project (g ^ (i.val / m) * partialProduct ⟨i.val % m, Nat.mod_lt _ hm⟩)) :
    n ≤ r * m := by
  let reduced (i : Fin n) : Fin r × Fin m :=
    (⟨(i.val / m) % r, Nat.mod_lt _ hr⟩, ⟨i.val % m, Nat.mod_lt _ hm⟩)
  have reduce_pow (k : ℕ) : g ^ k = g ^ (k % r) := by
    conv_lhs => rw [← Nat.mod_add_div k r, pow_add, pow_mul, hpow, one_pow, mul_one]
  have hred : Function.Injective reduced := by
    intro i j h
    apply hinj
    dsimp
    rw [reduce_pow (i.val / m), reduce_pow (j.val / m)]
    exact congrArg (fun x : Fin r × Fin m => project (g ^ x.1.val * partialProduct x.2)) h
  simpa using Fintype.card_le_of_injective reduced hred

theorem fixed_direction_invariant {R : Type*} [CommRing R] (a b u v s : R) :
    b * (u + s * a) + a * (v - s * b) = b * u + a * v := by
  ring

theorem coarse_level_step {F : Type*} [Field F] (h : (2 : F) ≠ 0) (t v : F) :
    let level := fun t v : F => v - t * (t + 1) / 2
    level (t + 1) (v + t + 1) = level t v ∧
      level (t - 1) (v - (t - 1)) = level t v + 1 := by
  dsimp
  constructor <;> field_simp <;> ring

theorem single_slot_bijective {A F : Type*} [AddGroup F] (slot : A → F) :
    Function.Bijective (fun x : A × F => (x.1, x.2 + slot x.1)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ he
    have hab : a = b := congrArg Prod.fst he
    subst b
    exact Prod.ext rfl (add_right_cancel (congrArg Prod.snd he))
  · rintro ⟨a, x⟩
    exact ⟨(a, x - slot a), Prod.ext rfl (sub_add_cancel _ _)⟩

end Gillibert.PrimeSixthHigherClass
