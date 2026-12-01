import Mathlib

/-!
# Fair traversal in maximal class at order p⁴

Arithmetic for the sparse two-color lifts, the signed coset traversals, and
the exceptional coset certificate in characteristic five.
-/

namespace Gillibert.PrimeFourthMaximal

theorem sparse_bound {p : ℚ} (hp : 3 ≤ p) :
    1 / p + 1 / p ^ 2 + 1 / p ^ 3 < 2 / (p + 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p + 1 := by positivity
  apply (lt_div_iff₀ hp1).2
  apply (lt_of_mul_lt_mul_right (a := p ^ 3))
  · have h : (p + 1) * (p ^ 2 + p + 1) < 2 * p ^ 3 := by
      have ht : 0 ≤ p - 3 := sub_nonneg.mpr hp
      have hdiff : 2 * p ^ 3 - (p + 1) * (p ^ 2 + p + 1) =
          (p - 3) ^ 3 + 7 * (p - 3) ^ 2 + 13 * (p - 3) + 2 := by ring
      rw [← sub_pos, hdiff]
      positivity
    have he : (1 / p + 1 / p ^ 2 + 1 / p ^ 3) * (p + 1) * p ^ 3 =
        (p + 1) * (p ^ 2 + p + 1) := by field_simp
    rwa [he]
  · positivity

section Coordinates

variable {F : Type*} [Field F]

def cosetCoordinate (b x y z i : F) : F :=
  z - i * y + (i ^ 2 / 2 - b * i) * x

def parabola (b j : F) : F := j ^ 2 / 2 + b * j

theorem translated_direction (h : (2 : F) ≠ 0) (b j i : F) :
    cosetCoordinate b 1 j (parabola b j) i = parabola b (j - i) := by
  unfold cosetCoordinate parabola
  field_simp
  ring

theorem pair_drift (h : (2 : F) ≠ 0) (b d i : F) :
    parabola b (-i) + parabola b (d - i) =
      (i - d / 2 - b) ^ 2 - (b ^ 2 - d ^ 2 / 4) := by
  have h4 : (4 : F) ≠ 0 := by
    convert mul_ne_zero h h using 1
    ring
  unfold parabola
  field_simp
  ring

theorem triple_drift (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (r i : F) :
    parabola 0 (-i) + parabola 0 (1 - i) + parabola 0 (r - i) =
      3 / 2 * ((i - (1 + r) / 3) ^ 2 + 2 / 9 * (r ^ 2 - r + 1)) := by
  have h9 : (9 : F) ≠ 0 := by
    convert mul_ne_zero h3 h3 using 1
    ring
  unfold parabola
  field_simp
  ring

theorem drift_bijective (offset drift : F → F) (h : ∀ i, drift i ≠ 0) :
    Function.Bijective (fun ri : F × F => (ri.1, offset ri.1 + ri.2 * drift ri.1)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, r⟩ ⟨j, s⟩ he
    have hij : i = j := congrArg Prod.fst he
    subst j
    have hrs : r * drift i = s * drift i := add_left_cancel (congrArg Prod.snd he)
    exact Prod.ext rfl (mul_right_cancel₀ (h i) hrs)
  · rintro ⟨i, z⟩
    refine ⟨(i, (z - offset i) / drift i), Prod.ext rfl ?_⟩
    dsimp
    rw [div_mul_cancel₀ _ (h i), add_sub_cancel]

def linearLevel (i y : F) : F := y - i ^ 2 + i * (i + 1) / 2

theorem linear_intra (h2 : (2 : F) ≠ 0) (i y : F) :
    linearLevel (i + 1) (y + i) = linearLevel i y := by
  unfold linearLevel
  field_simp
  ring

theorem linear_splice (h2 : (2 : F) ≠ 0) (i y : F) :
    linearLevel (i - 1) (y - i) = linearLevel i y - 1 := by
  unfold linearLevel
  field_simp
  ring

end Coordinates

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem characteristic_three :
    ∀ b τ : ZMod 3, ∃ neg : Bool, ∀ i : ZMod 3,
      τ + (if neg then -1 else 1) *
        ∑ j : ZMod 3, parabola b (j - i) ≠ 0 := by
  decide +kernel

theorem characteristic_five_regular :
    ∀ b : ZMod 5, b ≠ 0 → ∀ i : ZMod 5, parabola b (-i) + parabola b (b - i) ≠ 0 := by
  decide +kernel

theorem characteristic_seven :
    ∀ b i : ZMod 7,
      parabola b (-i) + parabola b ((if b = 0 then 1 else b) - i) ≠ 0 := by
  decide +kernel

abbrev TraceState := ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5

def exceptionalStep (s : TraceState) (signs : ℕ) : TraceState :=
  let (x, y, z, i) := s
  let a : ZMod 5 := if signs < 2 then 1 else -1
  let c : ZMod 5 := if signs % 2 = 0 then 1 else -1
  (x + a, y + a * i, z + a * parabola 0 i, i + c)

def exceptionalWord : List ℕ :=
  [0, 0, 0, 0, 2, 0, 0, 0, 3, 3, 1, 0, 1, 1, 1, 3, 1, 2, 0, 2, 3, 0, 2, 1]

def exceptionalCosets : List (ZMod 5 × ZMod 5) :=
  (exceptionalWord.scanl exceptionalStep (0, 0, 0, 0)).map fun (x, y, z, i) =>
    (i, cosetCoordinate 0 x y z i)

theorem exceptional_certificate :
    exceptionalWord.length = 24 ∧
      exceptionalWord.all (· < 4) = true ∧ exceptionalCosets.Nodup := by
  decide +kernel

#print axioms sparse_bound
#print axioms translated_direction
#print axioms pair_drift
#print axioms triple_drift
#print axioms drift_bijective
#print axioms linear_intra
#print axioms linear_splice
#print axioms characteristic_three
#print axioms characteristic_five_regular
#print axioms characteristic_seven
#print axioms exceptional_certificate

end Gillibert.PrimeFourthMaximal
