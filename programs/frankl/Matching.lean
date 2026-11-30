import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-!
# The inclusion-matching obstruction for Frankl's conjecture

The nonempty unions of edges of the cycle `0–3–2–1–4–0` give a Hall obstruction
at each point, even though each point belongs to ten of the sixteen rows.
-/

namespace Frankl

def matchingObstruction : Finset (Finset (Fin 5)) :=
  {{1, 2}, {0, 3}, {2, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}, {0, 4}, {1, 4},
   {0, 1, 4}, {1, 2, 4}, {0, 1, 2, 4}, {0, 3, 4}, {0, 1, 3, 4}, {0, 2, 3, 4},
   {1, 2, 3, 4}, {0, 1, 2, 3, 4}}

def matchingHallRows : Fin 5 → Finset (Finset (Fin 5)) :=
  ![{{1, 2}, {1, 2, 3}, {1, 2, 4}, {1, 2, 3, 4}},
    {{0, 3}, {0, 2, 3}, {0, 3, 4}, {0, 2, 3, 4}},
    {{0, 4}, {0, 1, 4}, {0, 3, 4}, {0, 1, 3, 4}},
    {{1, 4}, {0, 1, 4}, {1, 2, 4}, {0, 1, 2, 4}},
    {{2, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}}]

def matchingHallNeighbors : Fin 5 → Finset (Finset (Fin 5)) :=
  ![{{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 3, 4}},
    {{0, 1, 2, 3}, {0, 1, 3, 4}, {0, 1, 2, 3, 4}},
    {{0, 1, 2, 4}, {0, 2, 3, 4}, {0, 1, 2, 3, 4}},
    {{0, 1, 3, 4}, {1, 2, 3, 4}, {0, 1, 2, 3, 4}},
    {{0, 2, 3, 4}, {1, 2, 3, 4}, {0, 1, 2, 3, 4}}]

theorem matching_obstruction_properties :
    (∀ X ∈ matchingObstruction, ∀ Y ∈ matchingObstruction, X ∪ Y ∈ matchingObstruction) ∧
    matchingObstruction.card = 16 ∧
    (∀ i : Fin 5, (matchingObstruction.filter fun X => i ∈ X).card = 10) := by
  decide

theorem matching_obstruction_hall :
    ∀ i : Fin 5, (matchingHallRows i).card = 4 ∧ (matchingHallNeighbors i).card = 3 ∧
      (∀ X ∈ matchingHallRows i, X ∈ matchingObstruction ∧ i ∉ X) ∧
      (∀ Y ∈ matchingObstruction, i ∈ Y →
        (∃ X ∈ matchingHallRows i, X ⊆ Y) → Y ∈ matchingHallNeighbors i) := by
  decide

end Frankl
