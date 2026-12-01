module

public import Mathlib

/-
The two definitions below are copied verbatim, docstrings included, from `Challenge.lean` of the
entry `palomar/gillibert-fair-traversal` in koolkao/left-to-solve-palomar, commit
1f63617cfa38f5b7188862cfabc0f6f6118f9733 (Copyright 2026 Ming-Chih Kao, Apache License 2.0).
See `NOTICE`.
-/

/-!
# Definitions used by the statements

A verbatim copy of the definitions in `Challenge.lean`, so that the proof development and
`Solution.lean` use the same declarations.
-/

@[expose] public section

namespace FairTraversal

open SimpleGraph

/-- A fair family of walks: `r` walks `P i`, the `i`-th from `(ends i).1` to `(ends i).2`, each of them
Hamiltonian, such that each edge of `G` is an edge of exactly `k` of them. -/
def IsFairFamily {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {r : ℕ}
    (ends : Fin r → V × V) (P : ∀ i, G.Walk (ends i).1 (ends i).2) (k : ℕ) : Prop :=
  (∀ i, (P i).IsHamiltonian) ∧
    ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

/-- Fair Traversal holds for `G`: some nonempty finite family of Hamiltonian paths (repetitions allowed)
covers every edge the same positive number of times. -/
def HasFairTraversal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (r : ℕ) (ends : Fin r → V × V) (P : ∀ i, G.Walk (ends i).1 (ends i).2) (k : ℕ),
    0 < r ∧ 0 < k ∧ IsFairFamily G ends P k

end FairTraversal
