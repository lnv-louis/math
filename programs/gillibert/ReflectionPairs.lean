import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Compatible reflection pairs

An edge is indexed by its left endpoint and its reflection color. The
alternating order for two colors with unit difference visits every vertex;
deleting each edge of each selected cycle gives a constant incidence count.
-/

namespace Gillibert

open Finset

/-- At index `x`, the alternating cycle visits the left vertex `dx` and
then the right vertex `dx + a`, with `d = a - b`. -/
def reflectionOrder {n : ℕ} (a : ZMod n) (d : (ZMod n)ˣ) :
    ZMod n × Bool ≃ ZMod n × Bool where
  toFun v := ((d : ZMod n) * v.1 + if v.2 then a else 0, v.2)
  invFun v := ((↑d⁻¹ : ZMod n) * (v.1 - if v.2 then a else 0), v.2)
  left_inv v := by
    simp [← mul_assoc]
  right_inv v := by
    simp [← mul_assoc]

/-- The consecutive left-to-right and right-to-left edges have colors
`a` and `b`, respectively, including at the cyclic wraparound. -/
theorem reflectionOrder_steps {n : ℕ} (a b : ZMod n) (d : (ZMod n)ˣ)
    (hd : (d : ZMod n) = a - b) (x : ZMod n) :
    (reflectionOrder a d (x, true)).1 = (reflectionOrder a d (x, false)).1 + a ∧
      (reflectionOrder a d (x, true)).1 = (reflectionOrder a d (x + 1, false)).1 + b := by
  simp [reflectionOrder, mul_add, hd, sub_add_cancel, add_assoc]

variable {X S : Type*} [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]

/-- The two color classes of a cycle indexed by a color `c`. -/
def pairEdges (σ : Equiv.Perm S) (c : S) : Finset (X × S) :=
  univ ×ˢ {c, σ c}

/-- A fixed-point-free color permutation selects a family of pairs in
which every color occurs twice. Among all single-edge deletions from all
the pairs, each edge occurs `2 * (2 * |X| - 1)` times. -/
theorem pair_deletion_count (σ : Equiv.Perm S) (hσ : ∀ c, σ c ≠ c) (e : X × S) :
    (∑ c : S, ((pairEdges σ c).filter fun f => e ∈ (pairEdges σ c).erase f).card) =
      2 * (2 * Fintype.card X - 1) := by
  have hcard (c : S) : (pairEdges (X := X) σ c).card = 2 * Fintype.card X := by
    simp [pairEdges, Ne.symm (hσ c), mul_comm]
  have hfilter (c : S) :
      ((pairEdges σ c).filter fun f => e ∈ (pairEdges σ c).erase f).card =
        if e.2 = c ∨ e.2 = σ c then 2 * Fintype.card X - 1 else 0 := by
    have hmem : e ∈ pairEdges σ c ↔ e.2 = c ∨ e.2 = σ c := by
      simp [pairEdges]
    split_ifs with h
    · have he := hmem.mpr h
      suffices (pairEdges σ c).filter (fun f => e ∈ (pairEdges σ c).erase f) =
          (pairEdges σ c).erase e by
        rw [this, card_erase_of_mem he, hcard]
      ext f
      simp [he, ne_comm, and_comm]
    · simp [mem_erase, hmem.not.mpr h]
  simp_rw [hfilter]
  let k := 2 * Fintype.card X - 1
  change (∑ c : S, if e.2 = c ∨ e.2 = σ c then k else 0) = 2 * k
  have hsplit (c : S) : (if e.2 = c ∨ e.2 = σ c then k else 0) =
      (if e.2 = c then k else 0) + (if e.2 = σ c then k else 0) := by
    by_cases h : e.2 = c
    · subst c
      simp [Ne.symm (hσ e.2)]
    · simp [h]
  simp_rw [hsplit]
  rw [sum_add_distrib, Equiv.sum_comp σ (fun c => if e.2 = c then k else 0)]
  simp [two_mul]

#print axioms reflectionOrder_steps
#print axioms pair_deletion_count

end Gillibert
