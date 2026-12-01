import Mathlib

/-!
# Signed block lifts in class two

The cyclic-defect lift uses two translations on adjusted coset coordinates.
The rank-two lift controls the second coordinate independently of a coarse cycle.
-/

namespace Gillibert.ClassTwoTraversal

section Coordinates

variable {R : Type*} [CommRing R]

def level (i v w : R) : R := w - i * v

def adjusted (half i v w u : R) : R :=
  level i v w + half * i * (i + 1) * u

theorem level_step (i v w d η : R) :
    level (i + η) (v + d) (w + i * d) = level i v w - η * (v + d) := by
  unfold level
  ring

theorem adjusted_pos (half : R) (hh : 2 * half = 1) (i w u : R) :
    adjusted half (i + 1) ((i + 1) * u) (w + i * u) u =
      adjusted half i (i * u) w u := by
  unfold adjusted level
  linear_combination (i + 1) * u * hh

theorem adjusted_neg (half : R) (hh : 2 * half = 1) (i w u : R) :
    adjusted half (i - 1) ((i - 1) * u) (w - i * u) u =
      adjusted half i (i * u) w u - u := by
  unfold adjusted level
  linear_combination -(i * u) * hh

theorem adjusted_change_phase (half i q v w u t : R)
    (hv : q * v = 0) (hu : q * u = 0) :
    adjusted half (i + q) v (w - t) u = adjusted half i v w u - t := by
  unfold adjusted level
  linear_combination -hv + half * (2 * i + q + 1) * hu

theorem level_steer (i v w target η : R) (hη : η * η = 1) :
    let d := η * (level i v w - target) - v
    level (i + η) (v + d) (w + i * d) = target := by
  dsimp only
  rw [level_step]
  linear_combination -(level i v w - target) * hη

end Coordinates

theorem layer_bijective {α β : Type*} {visit : α → β}
    (hvisit : Function.Bijective visit) (γ : Type*) :
    Function.Bijective (fun u : γ × α => (visit u.2, u.1)) := by
  constructor
  · intro a b h
    exact Prod.ext (congrArg Prod.snd h) (hvisit.1 (congrArg Prod.fst h))
  · rintro ⟨b, c⟩
    obtain ⟨a, rfl⟩ := hvisit.2 b
    exact ⟨(c, a), rfl⟩

end Gillibert.ClassTwoTraversal
