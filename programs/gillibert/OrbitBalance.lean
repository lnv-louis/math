import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Exact orbit balance

For a finite group acting on a finite set, proportional total weights on
every orbit suffice to make the sum of all translates constant.
-/

namespace Gillibert

open Finset MulAction

variable {G E : Type*} [Group G] [Fintype G] [MulAction G E]

/-- Sum the translates of a weight function at one point. -/
def spread (w : E → ℕ) (e : E) : ℕ :=
  ∑ g : G, w (g • e)

private theorem spread_smul (w : E → ℕ) (e : E) (h : G) :
    spread (G := G) w (h • e) = spread (G := G) w e := by
  unfold spread
  simp_rw [← mul_smul]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g : G => w (g • e))

/-- If the orbit sums have common rate `q / d`, every point has the same
weighted count in the translated family. -/
theorem spread_of_proportional_orbits (w : E → ℕ) (d q : ℕ) (e : E)
    (s : Finset E) (hs : ∀ x, x ∈ s ↔ x ∈ orbit G e)
    (h : d * (∑ x ∈ s, w x) = s.card * q) :
    d * spread (G := G) w e = Fintype.card G * q := by
  have hn : 0 < s.card := card_pos.mpr ⟨e, (hs e).mpr (mem_orbit_self e)⟩
  have fixed (g : G) : ∑ x ∈ s, w (g • x) = ∑ x ∈ s, w x := by
    refine sum_bij (fun x _ => g • x) ?_ ?_ ?_ ?_
    · intro x hx
      exact (hs _).mpr (mem_orbit_of_mem_orbit g ((hs x).mp hx))
    · intro x _ y _ hxy
      simpa using congrArg (fun z : E => g⁻¹ • z) hxy
    · intro y hy
      exact ⟨g⁻¹ • y, (hs _).mpr (mem_orbit_of_mem_orbit g⁻¹ ((hs y).mp hy)), by simp⟩
    · intro x _
      rfl
  have count : s.card * spread (G := G) w e = Fintype.card G * (∑ x ∈ s, w x) := by
    calc
      _ = ∑ x ∈ s, spread (G := G) w x := by
        symm
        apply sum_const_nat
        intro x hx
        obtain ⟨g, rfl⟩ := mem_orbit_iff.mp ((hs x).mp hx)
        exact spread_smul w e g
      _ = ∑ g : G, ∑ x ∈ s, w (g • x) := sum_comm
      _ = _ := by simp [fixed]
  apply Nat.eq_of_mul_eq_mul_left hn
  calc
    _ = d * (s.card * spread (G := G) w e) := by ac_rfl
    _ = Fintype.card G * (d * (∑ x ∈ s, w x)) := by rw [count]; ac_rfl
    _ = _ := by rw [h]; ac_rfl

#print axioms spread_of_proportional_orbits

end Gillibert
