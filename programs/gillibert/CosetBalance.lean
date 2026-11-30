import Mathlib

/-!
# Coset-prefix bounds for fair traversal
-/

namespace Gillibert

/-- A Hamiltonian path that visits every coset of an order-`h` subgroup
in one block uses at least the uniform target number of prefix edges.
Here `N` is the group order, `e` is the size of the prefix's inverse-closed
generating set, and `d` is the size of the whole generating set. -/
theorem coset_prefix_dominates (N h d e : ℕ) (hh : 0 < h) (hdiv : h ∣ N)
    (he : e < h) (hed : e < d) :
    (N - 1) * e ≤ d * (N - N / h) := by
  obtain ⟨q, rfl⟩ := hdiv
  have hprod : h * q / h = q := by simp [hh.ne']
  have hprefix : h * e ≤ (h - 1) * d := by
    have he' : e ≤ h - 1 := by omega
    calc
      h * e = (h - 1) * e + e := by
        conv_lhs =>
          rw [← Nat.sub_add_cancel (by omega : 1 ≤ h), Nat.add_mul, Nat.one_mul]
      _ ≤ (h - 1) * e + (h - 1) := Nat.add_le_add_left he' _
      _ = (h - 1) * (e + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ (h - 1) * d := Nat.mul_le_mul_left _ hed
  have hsub : h * q - q = (h - 1) * q := by simp [Nat.sub_mul]
  rw [hprod, hsub]
  calc
    _ ≤ h * q * e := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    _ = q * (h * e) := by ac_rfl
    _ ≤ q * ((h - 1) * d) := Nat.mul_le_mul_left _ hprefix
    _ = _ := by ac_rfl

#print axioms coset_prefix_dominates

end Gillibert
