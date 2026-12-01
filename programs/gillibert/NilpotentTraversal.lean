import Mathlib

/-!
# Cartesian mixing and a central lifting obstruction

The mixing identity balances the two block orientations of a Cartesian product.
The finite check concerns Hamiltonian cycles in the quotient of the order-27
Heisenberg group by its center.
-/

namespace Gillibert

theorem cartesianMix {n m d e : ℚ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdn : d ≤ n - 1) (hem : e ≤ m - 1) :
    ∃ r s : ℚ, 0 < r ∧ 0 < s ∧
      r * ((n - 1) * m * e) + s * ((n - 1) * e) =
        r * ((m - 1) * d) + s * ((m - 1) * n * d) := by
  have hRow : (m - 1) * d < (n - 1) * m * e := calc
    (m - 1) * d ≤ (m - 1) * (n - 1) := mul_le_mul_of_nonneg_left hdn (by linarith)
    _ < m * (n - 1) := by gcongr <;> linarith
    _ ≤ (n - 1) * m * e := by
      simpa [mul_comm m] using mul_le_mul_of_nonneg_left he
        (mul_nonneg (by linarith) (by linarith) : 0 ≤ (n - 1) * m)
  have hCol : (n - 1) * e < (m - 1) * n * d := calc
    (n - 1) * e ≤ (n - 1) * (m - 1) := mul_le_mul_of_nonneg_left hem (by linarith)
    _ < n * (m - 1) := by gcongr <;> linarith
    _ ≤ (m - 1) * n * d := by
      simpa [mul_comm n] using mul_le_mul_of_nonneg_left hd
        (mul_nonneg (by linarith) (by linarith) : 0 ≤ (m - 1) * n)
  refine ⟨_, _, sub_pos.mpr hCol, sub_pos.mpr hRow, ?_⟩
  ring

namespace Heisenberg3

structure LiftState where
  x : ZMod 3
  y : ZMod 3
  voltage : ZMod 3

def LiftState.coord (v : LiftState) : ZMod 3 × ZMod 3 := (v.x, v.y)

def origin : LiftState := ⟨0, 0, 0⟩

/-- Right multiplication by a horizontal generator, its inverse, a
vertical generator, or its inverse, respectively. -/
def LiftState.step (v : LiftState) (d : Fin 4) : LiftState :=
  match d.val with
  | 0 => ⟨v.x + 1, v.y, v.voltage⟩
  | 1 => ⟨v.x - 1, v.y, v.voltage⟩
  | 2 => ⟨v.x, v.y + 1, v.voltage + v.x⟩
  | _ => ⟨v.x, v.y - 1, v.voltage - v.x⟩

/-- The successive lift states, excluding the starting state. -/
def liftTrace (v : LiftState) : List (Fin 4) → List LiftState
  | [] => []
  | d :: ds => v.step d :: liftTrace (v.step d) ds

def liftEnd (v : LiftState) (moves : List (Fin 4)) : LiftState :=
  moves.foldl LiftState.step v

private def checkCycles : ℕ → LiftState → List (ZMod 3 × ZMod 3) → Bool
  | 0, v, _ => (List.finRange 4).all fun d =>
      let u := v.step d
      decide (u.coord ≠ origin.coord ∨ u.voltage = 0)
  | n + 1, v, seen => (List.finRange 4).all fun d =>
      let u := v.step d
      decide (u.coord ∈ seen) || checkCycles n u (seen ++ [u.coord])

private theorem checkCycles_sound (n : ℕ) (v : LiftState) (seen : List (ZMod 3 × ZMod 3))
    (moves : List (Fin 4)) (hl : moves.length = n + 1)
    (hnd : (seen ++ (liftTrace v moves.dropLast).map LiftState.coord).Nodup)
    (hclose : (liftEnd v moves).coord = origin.coord)
    (hcheck : checkCycles n v seen = true) : (liftEnd v moves).voltage = 0 := by
  induction n generalizing v seen moves with
  | zero =>
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hl
    simp only [checkCycles, List.all_eq_true, decide_eq_true_eq] at hcheck
    exact (hcheck d (List.mem_finRange d)).resolve_left fun hneq => hneq hclose
  | succ n ih =>
    cases moves with
    | nil => simp at hl
    | cons d ds =>
      cases ds with
      | nil => simp at hl
      | cons d' ds =>
        let u := v.step d
        have hf : (seen ++ u.coord :: (liftTrace u (d' :: ds).dropLast).map
            LiftState.coord).Nodup := by simpa [liftTrace, u] using hnd
        have hnew : u.coord ∉ seen := fun h =>
          (List.nodup_append.mp hf).2.2 _ h _ (List.mem_cons_self ..) rfl
        have htail : checkCycles n u (seen ++ [u.coord]) = true := by
          have h := List.all_eq_true.mp hcheck d (List.mem_finRange d)
          simpa [u, hnew] using h
        refine ih u (seen ++ [u.coord]) (d' :: ds) ?_ ?_ hclose htail
        · simpa using hl
        · simpa [List.append_assoc] using hf

set_option maxHeartbeats 4000000 in
private theorem checkCycles_origin : checkCycles 8 origin [origin.coord] = true := by
  decide +kernel

/-- Every length-nine quotient cycle visiting nine distinct vertices, based
at the origin, returns its lift to voltage zero. -/
theorem hamiltonianCycle_voltage_zero (moves : List (Fin 4)) (hl : moves.length = 9)
    (hnd : (origin.coord :: (liftTrace origin moves.dropLast).map LiftState.coord).Nodup)
    (hclose : (liftEnd origin moves).coord = origin.coord) :
    (liftEnd origin moves).voltage = 0 := by
  exact checkCycles_sound 8 origin [origin.coord] moves hl hnd hclose checkCycles_origin

end Heisenberg3

end Gillibert
