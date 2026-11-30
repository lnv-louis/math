import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Word-to-set sunflower transfer

The graph of a word has one point per coordinate. If graphs have equal pairwise
intersections, a letter shared by two words at a coordinate is shared by all of them.
This transfers uniform set-family bounds to word families without changing the width.
-/

namespace SunflowerEquiv

open Finset

/-- The sunflower-free condition of the Left to Solve word-space step `R1.H2`. -/
def WordFree (r n m : ℕ) (W : Finset (Fin n → Fin m)) : Prop :=
  ∀ w : Fin r → Fin n → Fin m,
    (∀ i, w i ∈ W) →
    (∀ j : Fin n, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
    ∀ a b, w a = w b

/-- A `k`-uniform `r`-sunflower-free set family on `Fin v`. -/
def SetFree (r k v : ℕ) (H : Finset (Finset (Fin v))) : Prop :=
  (∀ S ∈ H, S.card = k) ∧
  ∀ A : Fin r → Finset (Fin v),
    (∀ i, A i ∈ H) →
    (∀ a b c d : Fin r, a ≠ b → c ≠ d → A a ∩ A b = A c ∩ A d) →
    ∀ a b, A a = A b

private def wordGraph {n m : ℕ} (w : Fin n → Fin m) : Finset (Fin (n * m)) :=
  univ.map ⟨fun j => finProdFinEquiv (j, w j), fun _ _ h =>
    congrArg Prod.fst (finProdFinEquiv.injective h)⟩

private theorem mem_wordGraph {n m : ℕ} (w : Fin n → Fin m) (j : Fin n) (x : Fin m) :
    finProdFinEquiv (j, x) ∈ wordGraph w ↔ w j = x := by
  rw [wordGraph, mem_map]
  change (∃ i ∈ (univ : Finset (Fin n)), finProdFinEquiv (i, w i) =
    finProdFinEquiv (j, x)) ↔ w j = x
  constructor
  · rintro ⟨i, _, h⟩
    have hpair := finProdFinEquiv.injective h
    have hij : i = j := congrArg Prod.fst hpair
    subst i
    exact congrArg Prod.snd hpair
  · rintro rfl
    exact ⟨j, mem_univ j, rfl⟩

private theorem wordGraph_injective {n m : ℕ} :
    Function.Injective (wordGraph (n := n) (m := m)) := by
  intro u w h
  funext j
  apply (mem_wordGraph u j (w j)).mp
  rw [h]
  exact (mem_wordGraph w j (w j)).mpr rfl

/-- The coordinate-letter graphs of a word family form a uniform set family of the same size. -/
theorem exists_wordToSet {r n m : ℕ} {W : Finset (Fin n → Fin m)}
    (hW : WordFree r n m W) :
    ∃ H : Finset (Finset (Fin (n * m))),
      H.card = W.card ∧ (∀ S ∈ H, S.card = n) ∧ SetFree r n (n * m) H := by
  let e : (Fin n → Fin m) ↪ Finset (Fin (n * m)) := ⟨wordGraph, wordGraph_injective⟩
  have hu : ∀ S ∈ W.map e, S.card = n := by
    intro S hS
    obtain ⟨w, _, rfl⟩ := mem_map.mp hS
    simp [e, wordGraph]
  refine ⟨W.map e, card_map e, hu, hu, ?_⟩
  intro A hA hinter
  have hpre (i : Fin r) : ∃ w ∈ W, wordGraph w = A i := mem_map.mp (hA i)
  choose w hw hgraph using hpre
  have hcoordinates (j : Fin n) :
      (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j) := by
    by_cases hinj : Function.Injective (fun i => w i j)
    · exact Or.inr hinj
    · obtain ⟨s, t, heq, hne⟩ : ∃ s t, ∃ (_ : w s j = w t j), s ≠ t := by
        simpa only [Function.Injective, not_forall] using hinj
      let p := finProdFinEquiv (j, w s j)
      have hp (i : Fin r) : p ∈ A i ↔ w i j = w s j := by
        rw [← hgraph i]
        exact mem_wordGraph (w i) j (w s j)
      have hst : p ∈ A s ∩ A t := mem_inter.mpr ⟨(hp s).mpr rfl, (hp t).mpr heq.symm⟩
      have hconst (i : Fin r) : w i j = w s j := by
        by_cases his : i = s
        · rw [his]
        · have hit : p ∈ A i ∩ A s := hinter s t i s hne his ▸ hst
          exact (hp i).mp (mem_inter.mp hit).1
      exact Or.inl (fun a b => (hconst a).trans (hconst b).symm)
  intro a b
  rw [← hgraph a, ← hgraph b, hW w hw hcoordinates a b]

/-- A cardinality bound at each set width is also a bound at that word width. -/
theorem word_base_le_set_base {r : ℕ} {B : ℕ → ℕ}
    (hB : ∀ n v (H : Finset (Finset (Fin v))), SetFree r n v H → H.card ≤ B n)
    {n m : ℕ} {W : Finset (Fin n → Fin m)} (hW : WordFree r n m W) :
    W.card ≤ B n := by
  obtain ⟨H, hcard, _, hH⟩ := exists_wordToSet hW
  rw [← hcard]
  exact hB n (n * m) H hH

end SunflowerEquiv

#print axioms SunflowerEquiv.exists_wordToSet
#print axioms SunflowerEquiv.word_base_le_set_base
