import Mathlib

/-!
# Splicing Heisenberg lifts and mixing path profiles

The three `Fin p` indices order vertices lexicographically, outermost
index first. The bijection and the four successor cases verify the
spliced path in coordinates.
-/

namespace Gillibert.Heisenberg

abbrev Point (R : Type*) := R × R × R

section Coordinates

variable {R : Type*} [CommRing R]

def mul (g h : Point R) : Point R :=
  (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + h.2.2 + g.1 * h.2.1)

theorem mul_assoc (g h k : Point R) : mul (mul g h) k = mul g (mul h k) := by
  simp only [mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

def swap (g : Point R) : Point R := (g.2.1, g.1, g.1 * g.2.1 - g.2.2)

theorem swap_involutive : Function.Involutive (swap : Point R → Point R) := by
  intro g
  simp [swap, mul_comm g.2.1 g.1]

theorem swap_mul (g h : Point R) : swap (mul g h) = mul (swap g) (swap h) := by
  simp only [mul, swap, Prod.mk.injEq, true_and]
  ring

def u : Point R := (1, 0, 0)
def v : Point R := (0, 1, 0)

theorem swap_u : swap (u : Point R) = v := by simp [swap, u, v]

def vertex (half h y j : R) : Point R := (j - y, y, h - y * (y + 1) * half)

theorem vertex_u (half h y j : R) : mul (vertex half h y j) u =
    vertex half h y (j + 1) := by
  simp only [mul, vertex, u, add_zero, mul_zero, Prod.mk.injEq, and_true]
  ring

theorem vertex_v {half : R} (hh : 2 * half = 1) (h y j : R) :
    mul (vertex half h y j) v = vertex half (h + (j + 1)) (y + 1) (j + 1) := by
  simp only [mul, vertex, v, add_zero, mul_one, Prod.mk.injEq, true_and]
  exact ⟨by ring, by linear_combination (y + 1) * hh⟩

end Coordinates

section Ordering

variable {p : ℕ}

def pathAt (half : ZMod p) (idx : Fin p × Fin p × Fin p) : Point (ZMod p) :=
  let (i, j, k) := idx
  vertex half i.val ((i.val : ZMod p) + j.val + if k.val + 1 = p then 1 else 0)
    ((k.val : ZMod p) + 1)

private theorem fin_cast_injective : Function.Injective (fun i : Fin p => (i.val : ZMod p)) := by
  intro i j hij
  apply Fin.ext
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    using congrArg ZMod.val hij

theorem pathAt_bijective [NeZero p] (half : ZMod p) : Function.Bijective (pathAt half) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp [ZMod.card]⟩
  rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ heq
  have hy := congrArg (fun g : Point (ZMod p) => g.2.1) heq
  have hx := congrArg (fun g : Point (ZMod p) => g.1) heq
  have hz := congrArg (fun g : Point (ZMod p) => g.2.2) heq
  simp only [pathAt, vertex] at hx hy hz
  rw [hy] at hx hz
  have hi : i = i' := fin_cast_injective (sub_left_injective hz)
  have hk : k = k' := fin_cast_injective (add_right_cancel (sub_left_injective hx))
  subst i'
  subst k'
  have hj : j = j' := fin_cast_injective (add_left_cancel (add_right_cancel hy))
  subst j'
  rfl

private theorem col_wrap {k : Fin p} (hk : k.val + 1 = p) :
    (k.val : ZMod p) + 1 = 0 := by
  rw [← Nat.cast_one, ← Nat.cast_add, hk, ZMod.natCast_self]

theorem next_col (half : ZMod p) (i j k k' : Fin p)
    (hs : k'.val = k.val + 1) (hk' : k'.val + 1 < p) :
    mul (pathAt half (i, j, k)) u = pathAt half (i, j, k') := by
  have hk : k.val + 1 ≠ p := by omega
  simp only [pathAt, if_neg hk, if_neg (Nat.ne_of_lt hk'), add_zero, vertex_u]
  simp only [hs, Nat.cast_add, Nat.cast_one]

theorem next_col_wrap {half : ZMod p} (hh : 2 * half = 1) (i j k k' : Fin p)
    (hs : k'.val = k.val + 1) (hk' : k'.val + 1 = p) :
    mul (pathAt half (i, j, k)) v = pathAt half (i, j, k') := by
  have hk : k.val + 1 ≠ p := by omega
  have hc : (k.val : ZMod p) + 1 + 1 = 0 := by
    simpa only [hs, Nat.cast_add, Nat.cast_one] using col_wrap hk'
  simp only [pathAt, if_neg hk, if_pos hk', add_zero, vertex_v hh, hc, col_wrap hk']

theorem next_row (half : ZMod p) (i j j' k k' : Fin p)
    (hs : j'.val = j.val + 1) (hk : k.val + 1 = p) (hk' : k'.val = 0)
    (hp : 1 < p) :
    mul (pathAt half (i, j, k)) u = pathAt half (i, j', k') := by
  have hn : k'.val + 1 ≠ p := by omega
  simp only [pathAt, if_pos hk, if_neg hn, col_wrap hk, vertex_u, add_zero]
  simp only [hs, hk', Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_assoc]

theorem next_lift {half : ZMod p} (hh : 2 * half = 1) (i i' j j' k k' : Fin p)
    (hs : i'.val = i.val + 1) (hj : j.val + 1 = p) (hk : k.val + 1 = p)
    (hj' : j'.val = 0) (hk' : k'.val = 0) (hp : 1 < p) :
    mul (pathAt half (i, j, k)) v = pathAt half (i', j', k') := by
  have hn : k'.val + 1 ≠ p := by omega
  simp only [pathAt, if_pos hk, if_neg hn, col_wrap hk, vertex_v hh, add_zero]
  simp only [hs, hj', hk', Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, zero_add,
    add_assoc, col_wrap hj]

theorem exists_half [Fact p.Prime] (hp : 2 < p) : ∃ half : ZMod p, 2 * half = 1 := by
  have hval : (2 : ZMod p).val = 2 := by
    simpa only [Nat.cast_ofNat, Nat.mod_eq_of_lt hp] using ZMod.val_natCast p 2
  have hn : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at hval
    omega
  exact ⟨(2 : ZMod p)⁻¹, mul_inv_cancel₀ hn⟩

end Ordering

theorem positive_mixing {X J B C k : ℚ} (hJ : 0 < J) (hC : 0 < C)
    (hB : 2 * C ≤ B) (hk : 1 ≤ k) (hX : k * J < X) :
    ∃ β γ : ℚ, 0 < β ∧ 0 < γ ∧ β * X + γ * C = k ∧
      β * J + γ * B = 1 ∧ γ * C < 1 / 2 := by
  have hBp : 0 < B := by linarith
  have hkB : C < k * B :=
    lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left hBp.le hk)
  have hd : 0 < X * B - J * C := by
    rw [sub_pos]
    calc
      J * C < J * (k * B) := mul_lt_mul_of_pos_left hkB hJ
      _ = (k * J) * B := by ring
      _ < X * B := mul_lt_mul_of_pos_right hX hBp
  let β := (k * B - C) / (X * B - J * C)
  let γ := (X - k * J) / (X * B - J * C)
  have hβ : 0 < β := div_pos (sub_pos.mpr hkB) hd
  have hγ : 0 < γ := div_pos (sub_pos.mpr hX) hd
  have hb : β * X + γ * C = k := by
    dsimp [β, γ]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact (div_eq_iff hd.ne').2 (by ring)
  have ha : β * J + γ * B = 1 := by
    dsimp [β, γ]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact (div_eq_iff hd.ne').2 (by ring)
  refine ⟨β, γ, hβ, hγ, hb, ha, ?_⟩
  have h1 := mul_pos hβ hJ
  have h2 := mul_le_mul_of_nonneg_left hB hγ.le
  linarith

theorem residual_rank {p s t : ℚ} (hp : 0 < p) (hs : 1 / 2 < s)
    (ht : t ≤ (p - 1) / 2) (ht₀ : 0 ≤ t) :
    1 / (p + 1) ≤ s / (s + t) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h := mul_lt_mul_of_pos_left hs hp
  linarith

#print axioms pathAt_bijective
#print axioms next_col
#print axioms next_col_wrap
#print axioms next_row
#print axioms next_lift
#print axioms exists_half
#print axioms mul_assoc
#print axioms swap_mul
#print axioms positive_mixing
#print axioms residual_rank

end Gillibert.Heisenberg
