module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

/-!
# Copies of `C₄` and of the star `K_{1,n}`

* `cycle4_of_two_common`: two distinct vertices with two distinct common
  neighbours give a copy of `cycleGraph 4`.
* `two_common_of_cycle4`: the converse.
* `star_contained_iff_degree`: `K_{1,n}` is contained in `G` exactly when some
  vertex of `G` has degree at least `n`.
-/

namespace Erdos552

open SimpleGraph

variable {V : Type*}

/-- Two distinct vertices `u`, `w` with two distinct common neighbours `a`, `b`
span a copy of `C₄` (the cycle `u a w b`). -/
theorem cycle4_of_two_common {G : SimpleGraph V} {u w a b : V} (huw : u ≠ w) (hab : a ≠ b)
    (hua : G.Adj u a) (hwa : G.Adj w a) (hub : G.Adj u b) (hwb : G.Adj w b) :
    (cycleGraph 4).IsContained G := by
  let f : Fin 4 → V := ![u, a, w, b]
  have h1 : u ≠ a := hua.ne
  have h2 : w ≠ a := hwa.ne
  have h3 : u ≠ b := hub.ne
  have h4 : w ≠ b := hwb.ne
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  have hom : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd h (by decide)
      | simp [f, hua, hwa, hub, hwb, hua.symm, hwa.symm, hub.symm, hwb.symm]
  exact ⟨Hom.toCopy ⟨f, fun {i j} h => hom i j h⟩ hinj⟩

/-- A copy of `C₄` gives two distinct vertices with two distinct common neighbours. -/
theorem two_common_of_cycle4 {G : SimpleGraph V} (h : (cycleGraph 4).IsContained G) :
    ∃ u w a b : V, u ≠ w ∧ a ≠ b ∧ G.Adj u a ∧ G.Adj w a ∧ G.Adj u b ∧ G.Adj w b := by
  obtain ⟨f⟩ := h
  have adj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) :=
    fun i j hij => f.toHom.map_adj hij
  refine ⟨f 0, f 2, f 1, f 3, ?_, ?_, adj 0 1 (by decide), adj 2 1 (by decide),
    adj 0 3 (by decide), adj 2 3 (by decide)⟩
  · intro e
    exact absurd (f.injective e) (by decide)
  · intro e
    exact absurd (f.injective e) (by decide)

/-- `K_{1,n}` (the star with `n` leaves) is contained in `G` exactly when some vertex
has degree at least `n`. -/
theorem star_contained_iff_degree [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (n : ℕ) :
    (completeBipartiteGraph Unit (Fin n)).IsContained G ↔ ∃ v, n ≤ G.degree v := by
  rw [isContained_iff_exists_le_comap]
  constructor
  · rintro ⟨f, hf⟩
    let v := f (Sum.inl ())
    let e : Fin n ↪ G.neighborSet v :=
      ⟨fun i => ⟨f (Sum.inr i), hf (show (completeBipartiteGraph Unit (Fin n)).Adj
          (Sum.inl ()) (Sum.inr i) by simp [completeBipartiteGraph])⟩,
        fun i j h => Sum.inr.inj (f.injective (congrArg Subtype.val h))⟩
    refine ⟨v, ?_⟩
    rw [← G.card_neighborSet_eq_degree v]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e
  · rintro ⟨v, hv⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin n) (β := G.neighborSet v) (by
        rw [Fintype.card_fin, G.card_neighborSet_eq_degree]
        exact hv)
    let f : Unit ⊕ Fin n → V := Sum.elim (fun _ => v) (fun i => (e i).val)
    have hn (i : Fin n) : G.Adj v (e i).val := (e i).property
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => simp
        | inr j => exact False.elim ((hn j).ne hab)
      | inr i =>
        cases b with
        | inl b => exact False.elim ((hn i).ne hab.symm)
        | inr j => exact congrArg Sum.inr (e.injective (Subtype.ext hab))
    · intro a b hab
      change G.Adj (f a) (f b)
      cases a <;> cases b <;> simp_all [completeBipartiteGraph, f, Adj.symm]

end Erdos552
