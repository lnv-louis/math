module

public import RamseyC4Star

public section

/-!
# Proved solution

Comparator checks that each declaration below has exactly the statement of its
counterpart in `Challenge.lean` and uses only the permitted axioms.
-/

open SimpleGraph

theorem Erdos552.ramsey_C4_star_upper_of_even (m : ℕ) (hm : 4 ≤ m) (heven : Even m)
    (G : SimpleGraph (Fin (m ^ 2 + m + 3))) :
    (cycleGraph 4).IsContained G ∨
      (completeBipartiteGraph Unit (Fin (m ^ 2 + 2))).IsContained Gᶜ :=
  Erdos552.upper_of_even m (m ^ 2 + 2) (m ^ 2 + m + 3) hm heven rfl rfl G

theorem Erdos552.ramsey_C4_star_102 :
    (∀ G : SimpleGraph (Fin 113),
      (cycleGraph 4).IsContained G ∨ (completeBipartiteGraph Unit (Fin 102)).IsContained Gᶜ) ∧
    (∃ G : SimpleGraph (Fin 112),
      ¬ (cycleGraph 4).IsContained G ∧
        ¬ (completeBipartiteGraph Unit (Fin 102)).IsContained Gᶜ) :=
  ⟨fun G => Erdos552.upper_of_even 10 102 113 (by decide) ⟨5, rfl⟩ rfl rfl G,
    ⟨Erdos552.witness, Erdos552.witness_not_cycle4, Erdos552.witness_compl_no_star⟩⟩
