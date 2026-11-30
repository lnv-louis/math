import Mathlib

/-!
# Mixing spoke-poor and spoke-rich paths in GP(m, k)

Weights for G9: a one-spoke Hamiltonian path and a Hamiltonian path with
`s ≥ (2m - 1) / 3` spokes balance the spoke orbit (size `m`) against the
rim orbit (size `2m`).
-/

namespace Gillibert

theorem gp_spoke_mix (m s : ℤ) (hm : 3 ≤ m) (hs : 2 * m - 1 ≤ 3 * s) :
    let α := 3 * s - (2 * m - 1)
    let β := 2 * m - 4
    0 ≤ α ∧ 0 < β ∧
      2 * (α * 1 + β * s) = α * (2 * m - 2) + β * (2 * m - 1 - s) := by
  refine ⟨by omega, by omega, by ring⟩

end Gillibert
