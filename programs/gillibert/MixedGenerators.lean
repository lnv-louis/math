import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Mixed rotation and reflection paths

The two prism orders visit each vertex once. The row order uses the matching
only at the join; the zigzag uses it at every column. A two-profile mixture
balances rotation and reflection counts.
-/

namespace Gillibert

variable {n : ℕ}

/-- Row-major order: traverse the false row, then the true row. -/
def rowOrder (a : ZMod n) (d : (ZMod n)ˣ) :
    ZMod n × Bool ≃ ZMod n × Bool where
  toFun v := ((d : ZMod n) * v.1 + if v.2 then a - d else 0, v.2)
  invFun v := ((↑d⁻¹ : ZMod n) * (v.1 - if v.2 then a - d else 0), v.2)
  left_inv v := by simp [← mul_assoc]
  right_inv v := by simp [← mul_assoc]

theorem rowOrder_steps (a : ZMod n) (d : (ZMod n)ˣ) :
    (∀ x b, rowOrder a d (x + 1, b) =
      ((rowOrder a d (x, b)).1 + d, (rowOrder a d (x, b)).2)) ∧
    rowOrder a d (0, true) = ((rowOrder a d (-1, false)).1 + a, true) := by
  constructor
  · intro x b
    simp [rowOrder, mul_add, add_right_comm]
  · simp [rowOrder, sub_eq_add_neg, add_comm]

/-- Column-major order: traverse the rung in each column, reversing its
direction on odd columns. -/
def zigzagOrder (a : ZMod n) (d : (ZMod n)ˣ) :
    ZMod n × Bool ≃ ZMod n × Bool where
  toFun v :=
    let b := if v.1.val % 2 = 0 then v.2 else !v.2
    ((d : ZMod n) * v.1 + if b then a else 0, b)
  invFun v :=
    let x := (↑d⁻¹ : ZMod n) * (v.1 - if v.2 then a else 0)
    (x, if x.val % 2 = 0 then v.2 else !v.2)
  left_inv v := by
    have (b : Bool) : (↑d⁻¹ : ZMod n) * ((d : ZMod n) * v.1 +
        (if b then a else 0) - (if b then a else 0)) = v.1 := by
      simp [← mul_assoc]
    dsimp only
    rw [this]
    split <;> simp_all
  right_inv v := by
    dsimp only
    obtain ⟨x, b⟩ := v
    cases b <;> simp [← mul_assoc]

theorem zigzagOrder_rung (a : ZMod n) (d : (ZMod n)ˣ) (x : ZMod n) :
    ((zigzagOrder a d (x, false)).2 = false ∧ zigzagOrder a d (x, true) =
      ((zigzagOrder a d (x, false)).1 + a, true)) ∨
    ((zigzagOrder a d (x, true)).2 = false ∧ zigzagOrder a d (x, false) =
      ((zigzagOrder a d (x, true)).1 + a, true)) := by
  by_cases h : x.val % 2 = 0 <;> simp [zigzagOrder, h]

theorem zigzagOrder_steps [NeZero n] [Fact (1 < n)] (a : ZMod n) (d : (ZMod n)ˣ)
    (x : ZMod n) (hx : x.val + 1 < n) :
    zigzagOrder a d (x + 1, false) =
      ((zigzagOrder a d (x, true)).1 + d, (zigzagOrder a d (x, true)).2) := by
  have hv : (x + 1).val = x.val + 1 := by
    rw [ZMod.val_add_of_lt (by simpa [ZMod.val_one] using hx), ZMod.val_one]
  by_cases h : x.val % 2 = 0
  · have h' : (x + 1).val % 2 ≠ 0 := by omega
    simp [zigzagOrder, h, h', mul_add, add_right_comm]
  · have h' : (x + 1).val % 2 = 0 := by omega
    simp [zigzagOrder, h, h', mul_add]

/-- With total length `t` and `k` rotation classes of twice the size
of the `l` reflection classes, mix profiles with 1 and `h` reflection
edges. The two weighted totals are in the ratio `2k : l`. -/
theorem mixed_profile (t h k l : ℕ) (hl : 0 < l) (hh : 1 < h) (hht : h ≤ t)
    (hlo : 2 * k + l ≤ t * l) (hhi : t * l ≤ (2 * k + l) * h) :
    ∃ u v : ℕ, 0 < u + v ∧
      u * 1 + v * h = (h - 1) * t * l ∧
      u * (t - 1) + v * (t - h) = (h - 1) * t * (2 * k) := by
  let D := 2 * k + l
  let u := D * h - t * l
  let v := t * l - D
  have hu : u + t * l = D * h := Nat.sub_add_cancel hhi
  have hv : v + D = t * l := Nat.sub_add_cancel hlo
  have huv : u + v + D = D * h := by omega
  have hpred : h - 1 + 1 = h := by omega
  have hn : u + v = D * (h - 1) := by
    have H := congrArg (D * ·) hpred
    rw [Nat.mul_add, Nat.mul_one] at H
    omega
  have hR : u + v * h = (h - 1) * t * l := by
    have H := congrArg (h * ·) hv
    rw [Nat.mul_add, Nat.mul_comm h v, Nat.mul_comm h D] at H
    have H' := congrArg ((t * l) * ·) hpred
    rw [Nat.mul_add, Nat.mul_one] at H'
    rw [show (h - 1) * t * l = (t * l) * (h - 1) by ring]
    rw [Nat.mul_comm (t * l) h] at H'
    omega
  refine ⟨u, v, ?_, by simpa using hR, ?_⟩
  · rw [hn]
    exact Nat.mul_pos (by omega) (by omega)
  · have H₁ := congrArg (u * ·) (Nat.sub_add_cancel (show 1 ≤ t by omega))
    have H₂ := congrArg (v * ·) (Nat.sub_add_cancel hht)
    rw [Nat.mul_add, Nat.mul_one] at H₁
    rw [Nat.mul_add] at H₂
    have H₃ : u * t + v * t = (h - 1) * t * (2 * k) + (h - 1) * t * l := by
      rw [← Nat.add_mul, hn]
      dsimp [D]
      ring
    omega

theorem mixed_profile_bounds (n k l : ℕ) (hn : 2 ≤ n) (hl : 0 < l)
    (hdegree : 2 * k + l ≤ 2 * n - 1) :
    2 * k + l ≤ (2 * n - 1) * l ∧
      ((n - 1) * l ≤ 2 * n * k → (2 * n - 1) * l ≤ (2 * k + l) * n) := by
  refine ⟨hdegree.trans (Nat.le_mul_of_pos_right _ hl), ?_⟩
  intro h
  calc
    (2 * n - 1) * l = n * l + (n - 1) * l := by
      rw [← Nat.add_mul]
      congr 1
      omega
    _ ≤ n * l + 2 * n * k := Nat.add_le_add_left h _
    _ = (2 * k + l) * n := by ring

#print axioms rowOrder_steps
#print axioms zigzagOrder_rung
#print axioms zigzagOrder_steps
#print axioms mixed_profile
#print axioms mixed_profile_bounds

end Gillibert
