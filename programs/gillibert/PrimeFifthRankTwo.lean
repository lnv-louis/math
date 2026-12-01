import Mathlib

/-!
# Order-p⁵ index-p³ lifts

Coordinate changes for the outside-line digraph, and the two rank-two splices.
-/

namespace Gillibert.PrimeFifthRankTwo

section OutsideLine

variable {F : Type*} [Field F]

def offsetY (a e t : F) : F :=
  a * t * (t - 1) / 2 + e * t

def offsetZ (a e t : F) : F :=
  a ^ 2 * t * (t - 1) * (2 * t - 1) / 12 + a * e * t * (t - 1) / 2 + e ^ 2 * t / 2

theorem offsetY_succ [NeZero (2 : F)] (a e t : F) :
    offsetY a e (t + 1) = offsetY a e t + (a * t + e) := by
  unfold offsetY
  field_simp [NeZero.ne (2 : F)]
  ring

theorem offsetZ_succ [NeZero (2 : F)] [NeZero (12 : F)] (a e t : F) :
    offsetZ a e (t + 1) = offsetZ a e t + (a * t + e) ^ 2 / 2 := by
  unfold offsetZ
  field_simp [NeZero.ne (2 : F), NeZero.ne (12 : F)]
  ring

def heisenbergMul (x y : F × F × F) : F × F × F :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1)

def adjust (a e : F) (x : F × F × F) : F × F × F :=
  (x.1, (x.2.1 - offsetY a e x.1) / e, (x.2.2 - offsetZ a e x.1) / (e * a))

def adjustEquiv (a e : F) (ha : a ≠ 0) (he : e ≠ 0) : (F × F × F) ≃ (F × F × F) where
  toFun := adjust a e
  invFun := fun (t, u, v) => (t, u * e + offsetY a e t, v * (e * a) + offsetZ a e t)
  left_inv := by
    rintro ⟨t, y, z⟩
    simp [adjust, he, ha]
  right_inv := by
    rintro ⟨t, u, v⟩
    simp [adjust, he, ha]

theorem positive_transition [NeZero (2 : F)] [NeZero (12 : F)] (a e t y z : F) :
    adjust a e (t + 1, y + (a * t + e), z + (a * t + e) ^ 2 / 2) =
      heisenbergMul (adjust a e (t, y, z)) (1, 0, 0) := by
  simp only [adjust, heisenbergMul, offsetY_succ, offsetZ_succ, mul_zero, add_zero]
  congr 2 <;> ring

theorem negative_transition [NeZero (2 : F)] [NeZero (12 : F)]
    (a e t y z : F) (ha : a ≠ 0) (he : e ≠ 0) :
    adjust a e (t - 1, y - a * (t - 1), z - (a * (t - 1)) ^ 2 / 2) =
      heisenbergMul (adjust a e (t, y, z)) (-1, 1, -1 + e / (2 * a)) := by
  have hy := offsetY_succ a e (t - 1)
  have hz := offsetZ_succ a e (t - 1)
  rw [sub_add_cancel] at hy hz
  simp only [adjust, heisenbergMul, hy, hz, mul_one]
  congr 2 <;> field_simp [he, ha, NeZero.ne (2 : F)] <;> ring

theorem generator_swap (v : F) :
    heisenbergMul (1, 0, 0) (-1, 1, v) =
      heisenbergMul (heisenbergMul (-1, 1, v) (1, 0, 0)) (0, 0, 1) := by
  simp [heisenbergMul]

end OutsideLine

section RankTwo

variable {F : Type*} [Field F]

theorem opposite_splice (i j delta k z : F) (hij : i ≠ j) (hd : delta ≠ 0) :
    (k + delta + (-delta), z + i * delta + j * (-delta)) =
      (k, z + (i - j) * delta) ∧ z + (i - j) * delta ≠ z := by
  constructor
  · congr 1 <;> ring
  · exact fun h => mul_ne_zero (sub_ne_zero.mpr hij) hd (add_left_cancel (h.trans (add_zero z).symm))

theorem triangular_cancellation (base₂ base₃ d₂ d₃ slope : F)
    (hd : d₂ ≠ 0) (hs : slope ≠ 0) :
    ∃ u s : F, base₂ + u * d₂ = 0 ∧ base₃ + u * d₃ + s * slope = 1 := by
  let u := -base₂ / d₂
  refine ⟨u, (1 - (base₃ + u * d₃)) / slope, ?_, ?_⟩
  · simp [u, div_mul_cancel₀ _ hd]
  · rw [div_mul_cancel₀ _ hs]
    ring

end RankTwo

#print axioms adjustEquiv
#print axioms positive_transition
#print axioms negative_transition
#print axioms generator_swap
#print axioms opposite_splice
#print axioms triangular_cancellation

end Gillibert.PrimeFifthRankTwo
