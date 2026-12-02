import Mathlib.Tactic

namespace Erdos552

theorem compressed_square {R : Type*} [Ring R] (A P : R) (hP : P * P = P) :
    P * A ^ 2 * P = (P * A * P) ^ 2 + P * A * (1 - P) * A * P := by
  have h : (P * A * P) ^ 2 = P * A * P * A * P := by
    calc
      _ = P * A * (P * P) * A * P := by noncomm_ring
      _ = _ := by rw [hP]
  rw [h]
  noncomm_ring

theorem defect_at_saving_order {n d : ℤ} (hs : d ^ 2 < n) :
    2 * d ≤ n + d - 1 - d * (d - 1) := by
  have hn : d ^ 2 + 1 ≤ n := by omega
  nlinarith

end Erdos552
