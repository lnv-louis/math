import Lift
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum

namespace SunflowerLift

open Finset

private abbrev Block := Finset (Fin 6)

private def avoiding (A : Block) : Finset Block :=
  projectiveSeed.filter (Disjoint A)

/-- Disjoint seed members, represented by their two nonempty slices and a tag for the block pair. -/
def disjointTriangleChoices (A B C : Block) :
    Finset ((Block × Block) ⊕ ((Block × Block) ⊕ (Block × Block))) :=
  (avoiding A ×ˢ avoiding B).disjSum
    ((avoiding A ×ˢ avoiding C).disjSum (avoiding B ×ˢ avoiding C))

/-- Slice patterns belonging to the triangle substitution. -/
def TriangleMember (A B C : Block) : Prop :=
  (A = ∅ ∧ B ∈ projectiveSeed ∧ C ∈ projectiveSeed) ∨
  (B = ∅ ∧ A ∈ projectiveSeed ∧ C ∈ projectiveSeed) ∨
  (C = ∅ ∧ A ∈ projectiveSeed ∧ B ∈ projectiveSeed)

private def avoidProfile (A : Block) : Prop :=
  (A.card = 0 → (avoiding A).card = 10) ∧
  (A.card ≤ 1 → 5 ≤ (avoiding A).card) ∧
  (A.card ≤ 2 → 2 ≤ (avoiding A).card) ∧
  (A.card = 3 → ((avoiding A).card = 0 ↔ A ∈ projectiveSeed))

set_option maxRecDepth 4000 in
private theorem avoidProfile_all (A : Block) : avoidProfile A := by
  change (A.card = 0 → (avoiding A).card = 10) ∧
    (A.card ≤ 1 → 5 ≤ (avoiding A).card) ∧
    (A.card ≤ 2 → 2 ≤ (avoiding A).card) ∧
    (A.card = 3 → ((avoiding A).card = 0 ↔ A ∈ projectiveSeed))
  have h : ∀ S ∈ (univ : Finset (Fin 6)).powerset,
      (S.card = 0 → (avoiding S).card = 10) ∧
      (S.card ≤ 1 → 5 ≤ (avoiding S).card) ∧
      (S.card ≤ 2 → 2 ≤ (avoiding S).card) ∧
      (S.card = 3 → ((avoiding S).card = 0 ↔ S ∈ projectiveSeed)) := by decide
  exact h A (by simp)

private theorem count_sorted {A B C : Block}
    (hAB : A.card ≤ B.card) (hBC : B.card ≤ C.card)
    (hsize : A.card + B.card + C.card ≤ 6) (hnew : ¬ TriangleMember A B C) :
    10 ≤ (disjointTriangleChoices A B C).card := by
  obtain ⟨a0, a1, a2, _⟩ := avoidProfile_all A
  obtain ⟨_, _, b2, b3⟩ := avoidProfile_all B
  obtain ⟨_, _, c2, c3⟩ := avoidProfile_all C
  simp only [disjointTriangleChoices, card_disjSum, card_product]
  by_cases hb : 3 ≤ B.card
  · have ha : A.card = 0 := by omega
    have hbe : B.card = 3 := by omega
    have hce : C.card = 3 := by omega
    have hn : ¬ (B ∈ projectiveSeed ∧ C ∈ projectiveSeed) := by
      intro h
      exact hnew (Or.inl ⟨card_eq_zero.mp ha, h⟩)
    by_cases hB : B ∈ projectiveSeed
    · have hC : 1 ≤ (avoiding C).card := by
        have : (avoiding C).card ≠ 0 := fun h => hn ⟨hB, (c3 hce).mp h⟩
        omega
      have hm := Nat.mul_le_mul (Nat.le_of_eq (a0 ha).symm) hC
      omega
    · have hB' : 1 ≤ (avoiding B).card := by
        have : (avoiding B).card ≠ 0 := fun h => hB ((b3 hbe).mp h)
        omega
      have hm := Nat.mul_le_mul (Nat.le_of_eq (a0 ha).symm) hB'
      omega
  · by_cases hc : 3 ≤ C.card
    · have hm := Nat.mul_le_mul (a1 (by omega)) (b2 (by omega))
      omega
    · have ha := a2 (by omega)
      have hb' := b2 (by omega)
      have hc' := c2 (by omega)
      have hab := Nat.mul_le_mul ha hb'
      have hac := Nat.mul_le_mul ha hc'
      have hbc := Nat.mul_le_mul hb' hc'
      omega

/-- An outside six-set is disjoint from at least ten of the 300 seed members.
The three slices may have fewer than six points in total if the set uses outside points. -/
theorem ten_disjoint_triangle_choices {A B C : Block}
    (hsize : A.card + B.card + C.card ≤ 6) (hnew : ¬ TriangleMember A B C) :
    10 ≤ (disjointTriangleChoices A B C).card := by
  have h (X Y Z : Block) (hXY : X.card ≤ Y.card) (hYZ : Y.card ≤ Z.card)
      (hs : X.card + Y.card + Z.card ≤ 6) (hn : ¬ TriangleMember X Y Z) :
      10 ≤ (avoiding X).card * (avoiding Y).card +
        ((avoiding X).card * (avoiding Z).card + (avoiding Y).card * (avoiding Z).card) := by
    simpa only [disjointTriangleChoices, card_disjSum, card_product] using
      count_sorted hXY hYZ hs hn
  simp only [disjointTriangleChoices, card_disjSum, card_product]
  by_cases hAB : A.card ≤ B.card
  · by_cases hBC : B.card ≤ C.card
    · exact h A B C hAB hBC hsize hnew
    · by_cases hAC : A.card ≤ C.card
      · simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          h A C B hAC (by omega) (by omega)
            (by simpa only [TriangleMember, and_comm, and_left_comm, or_comm, or_left_comm] using hnew)
      · simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          h C A B (by omega) hAB (by omega)
            (by simpa only [TriangleMember, and_comm, and_left_comm, or_comm, or_left_comm] using hnew)
  · by_cases hAC : A.card ≤ C.card
    · simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        h B A C (by omega) hAC (by omega)
          (by simpa only [TriangleMember, and_comm, and_left_comm, or_comm, or_left_comm] using hnew)
    · by_cases hBC : B.card ≤ C.card
      · simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          h B C A hBC (by omega) (by omega)
            (by simpa only [TriangleMember, and_comm, and_left_comm, or_comm, or_left_comm] using hnew)
      · simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          h C B A (by omega) (by omega) (by omega)
            (by simpa only [TriangleMember, and_comm, and_left_comm, or_comm, or_left_comm] using hnew)

end SunflowerLift
