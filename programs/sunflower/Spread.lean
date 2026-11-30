import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

/-!
# A finite seed for the strict-spread obstruction

The ten triangles are the six-vertex projective-plane triangulation.
Composing the seed with itself and taking two disjoint copies gives the width-nine
construction in RESULTS.md.
-/

namespace SunflowerSpread

open Finset

def projectiveSeed : Finset (Finset (Fin 6)) :=
  {{0, 1, 5}, {0, 1, 3}, {1, 2, 5}, {1, 2, 4}, {2, 3, 5},
   {0, 2, 3}, {3, 4, 5}, {1, 3, 4}, {0, 4, 5}, {0, 2, 4}}

def TripleFree {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
    ¬ (A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C)

instance {α : Type*} [DecidableEq α] (F : Finset (Finset α)) :
    Decidable (TripleFree F) :=
  inferInstanceAs (Decidable (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
    ¬ (A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C)))

def maxSeedCodegree : ℕ → ℕ
  | 0 => 10
  | 1 => 5
  | 2 => 2
  | 3 => 1
  | _ => 0

theorem projectiveSeed_properties :
    projectiveSeed.card = 10 ∧
    (∀ A ∈ projectiveSeed, A.card = 3) ∧
    (∀ A ∈ projectiveSeed, ∀ B ∈ projectiveSeed, (A ∩ B).Nonempty) ∧
    TripleFree projectiveSeed ∧
    (∀ T ∈ (univ : Finset (Fin 6)).powerset,
      (projectiveSeed.filter (T ⊆ ·)).card ≤ maxSeedCodegree T.card) ∧
    (∀ j : Fin 4, ∃ T ∈ (univ : Finset (Fin 6)).powerset,
      T.card = j.val ∧ (projectiveSeed.filter (T ⊆ ·)).card = maxSeedCodegree j.val) := by
  decide

/-- The worst contribution from one occupied inner block at spread parameter three. -/
theorem innerBlock_bound :
    ∀ j : Fin 4, 0 < j.val → 3 ^ j.val * maxSeedCodegree j.val ≤ 27 := by
  decide

/-- The bounds for one, two or three occupied outer blocks, before normalization. -/
theorem doubledComposition_bound :
    ∀ q : Fin 4, 0 < q.val →
      maxSeedCodegree q.val * 27 ^ q.val * 10 ^ (3 - q.val) < 2 * 10 ^ 4 := by
  decide

theorem doubledComposition_size : 3 ^ (9 : ℕ) < 2 * 10 ^ 4 := by
  decide

#print axioms projectiveSeed_properties
#print axioms innerBlock_bound
#print axioms doubledComposition_bound
#print axioms doubledComposition_size

end SunflowerSpread
