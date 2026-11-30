import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.FinCases

/-!
# Lower bounds for the word-space constant `D`

At `r = 3`, a cap of nine words in `Fin 3 → Fin 3` has no three distinct words
that, in every coordinate, are all equal or pairwise distinct. At `r = 4`,
twenty-eight words in `Fin 3 → Fin 4` have no four such words.
-/

namespace SunflowerWords

/-- The sunflower-free condition of the Left to Solve word-space step `R1.H2`. -/
def WordFree (r n m : ℕ) (W : Finset (Fin n → Fin m)) : Prop :=
  ∀ w : Fin r → Fin n → Fin m,
    (∀ i, w i ∈ W) →
    (∀ j : Fin n, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
    ∀ a b, w a = w b

def toWord (t : Fin 3 × Fin 3 × Fin 3) : Fin 3 → Fin 3 := ![t.1, t.2.1, t.2.2]

theorem toWord_injective : Function.Injective toWord := by
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [toWord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- A maximum cap in `AG(3,3)`, as coordinate triples. -/
def capTriples : Finset (Fin 3 × Fin 3 × Fin 3) :=
  {(0, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 2, 0),
   (2, 1, 1), (2, 1, 2), (2, 2, 1), (2, 2, 2)}

def cap : Finset (Fin 3 → Fin 3) := capTriples.map ⟨toWord, toWord_injective⟩

def Line (x y z : Fin 3 → Fin 3) : Prop :=
  ∀ j, (x j = y j ∧ y j = z j) ∨ (x j ≠ y j ∧ x j ≠ z j ∧ y j ≠ z j)

instance (x y z : Fin 3 → Fin 3) : Decidable (Line x y z) := by
  unfold Line
  infer_instance

theorem cap_card : cap.card = 9 := by
  rw [cap, Finset.card_map]
  decide

theorem capTriples_noLine : ∀ s ∈ capTriples, ∀ t ∈ capTriples, ∀ u ∈ capTriples,
    Line (toWord s) (toWord t) (toWord u) → s = t ∧ t = u := by
  decide

theorem cap_wordFree : WordFree 3 3 3 cap := by
  intro w hw hcol
  have hpre : ∀ i, ∃ s ∈ capTriples, toWord s = w i := fun i => by
    simpa [cap] using hw i
  choose s hs hsw using hpre
  have hline : Line (toWord (s 0)) (toWord (s 1)) (toWord (s 2)) := by
    simp only [hsw]
    intro j
    rcases hcol j with h | h
    · exact Or.inl ⟨h 0 1, h 1 2⟩
    · refine Or.inr ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · exact absurd (h e) (by decide)
      · exact absurd (h e) (by decide)
      · exact absurd (h e) (by decide)
  obtain ⟨h01, h12⟩ := capTriples_noLine _ (hs 0) _ (hs 1) _ (hs 2) hline
  have hall : ∀ i, w i = w 0 := by
    intro i
    rw [← hsw i, ← hsw 0]
    fin_cases i
    · rfl
    · exact congrArg toWord h01.symm
    · exact congrArg toWord (h01.trans h12).symm
  intro a b
  rw [hall a, hall b]

/-- No constant `D ≤ 2` satisfies the word-space bound of `R1.H2` at `r = 3`. -/
theorem three_le_of_bound (D : ℕ)
    (hD : ∀ (n m : ℕ) (W : Finset (Fin n → Fin m)), WordFree 3 n m W → W.card ≤ D ^ n) :
    3 ≤ D := by
  have h := hD 3 3 cap cap_wordFree
  rw [cap_card] at h
  by_contra hlt
  have : D ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

/-! ### Four petals: `D ≥ 4` -/

def toWord4 (t : Fin 4 × Fin 4 × Fin 4) : Fin 3 → Fin 4 := ![t.1, t.2.1, t.2.2]

theorem toWord4_injective : Function.Injective toWord4 := by
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [toWord4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Twenty-eight words of length three with no four-petal sunflower. -/
def quadTriples : Finset (Fin 4 × Fin 4 × Fin 4) :=
  {(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0),
   (0, 2, 1), (0, 2, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1),
   (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2),
   (2, 1, 0), (2, 1, 1), (2, 1, 3), (2, 2, 2), (2, 3, 2), (3, 2, 0), (3, 2, 1)}

def quad : Finset (Fin 3 → Fin 4) := quadTriples.map ⟨toWord4, toWord4_injective⟩

def Line3 (x y z : Fin 3 → Fin 4) : Prop :=
  ∀ j, (x j = y j ∧ y j = z j) ∨ (x j ≠ y j ∧ x j ≠ z j ∧ y j ≠ z j)

def Line4 (x y z u : Fin 3 → Fin 4) : Prop :=
  ∀ j, (x j = y j ∧ y j = z j ∧ z j = u j) ∨
    (x j ≠ y j ∧ x j ≠ z j ∧ x j ≠ u j ∧ y j ≠ z j ∧ y j ≠ u j ∧ z j ≠ u j)

instance (x y z : Fin 3 → Fin 4) : Decidable (Line3 x y z) := by
  unfold Line3
  infer_instance

instance (x y z u : Fin 3 → Fin 4) : Decidable (Line4 x y z u) := by
  unfold Line4
  infer_instance

theorem quad_card : quad.card = 28 := by
  rw [quad, Finset.card_map]
  decide

/-- Every four-petal line restricts to a three-petal line, so the check runs over triples. -/
theorem quadTriples_noLine : ∀ s ∈ quadTriples, ∀ t ∈ quadTriples, s ≠ t →
    ∀ u ∈ quadTriples, Line3 (toWord4 s) (toWord4 t) (toWord4 u) →
    ∀ v ∈ quadTriples, ¬ Line4 (toWord4 s) (toWord4 t) (toWord4 u) (toWord4 v) := by
  decide +kernel

theorem quad_wordFree : WordFree 4 3 4 quad := by
  intro w hw hcol
  have hpre : ∀ i, ∃ s ∈ quadTriples, toWord4 s = w i := fun i => by
    simpa [quad] using hw i
  choose s hs hsw using hpre
  have hline : Line4 (w 0) (w 1) (w 2) (w 3) := by
    intro j
    rcases hcol j with h | h
    · exact Or.inl ⟨h 0 1, h 1 2, h 2 3⟩
    · refine Or.inr ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_,
        fun e => ?_⟩ <;> exact absurd (h e) (by decide)
  have h01 : w 0 = w 1 := by
    by_contra hne
    have hst : s 0 ≠ s 1 := fun e => hne (by rw [← hsw 0, ← hsw 1, e])
    have h3 : Line3 (w 0) (w 1) (w 2) := fun j => by
      rcases hline j with h | h
      · exact Or.inl ⟨h.1, h.2.1⟩
      · exact Or.inr ⟨h.1, h.2.1, h.2.2.2.1⟩
    rw [← hsw 0, ← hsw 1, ← hsw 2] at h3
    rw [← hsw 0, ← hsw 1, ← hsw 2, ← hsw 3] at hline
    exact quadTriples_noLine _ (hs 0) _ (hs 1) hst _ (hs 2) h3 _ (hs 3) hline
  have hall : ∀ i, w i = w 0 := by
    intro i
    funext j
    rcases hcol j with h | h
    · exact h i 0
    · exact absurd (congrFun h01 j) (fun e => absurd (h e) (by decide))
  intro a b
  rw [hall a, hall b]

/-- No constant `D ≤ 3` satisfies the word-space bound of `R1.H2` at `r = 4`. -/
theorem four_le_of_bound (D : ℕ)
    (hD : ∀ (n m : ℕ) (W : Finset (Fin n → Fin m)), WordFree 4 n m W → W.card ≤ D ^ n) :
    4 ≤ D := by
  have h := hD 3 4 quad quad_wordFree
  rw [quad_card] at h
  by_contra hlt
  have : D ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

#print axioms three_le_of_bound
#print axioms four_le_of_bound

end SunflowerWords
