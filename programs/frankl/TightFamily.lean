import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Families at or below half frequency

A union-closed family with every frequency at most half must contain the
empty row unless Frankl's conjecture fails: adjoining the empty row keeps
union closure and makes every frequency strictly below half. Block cubes,
the unions of disjoint nonempty blocks, have `2 ^ d` rows and every point
of their support at exactly half.
-/

namespace Frankl.Tight

open Finset

variable {α : Type*} [DecidableEq α]

def UnionClosed (G : Finset (Finset α)) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G

def count (G : Finset (Finset α)) (i : α) : ℕ :=
  (G.filter fun A => i ∈ A).card

theorem count_insert_empty (G : Finset (Finset α)) (i : α) :
    count (insert ∅ G) i = count G i := by
  unfold count
  rw [filter_insert]
  simp

theorem unionClosed_insert_empty {G : Finset (Finset α)} (hG : UnionClosed G) :
    UnionClosed (insert ∅ G) := by
  intro A hA B hB
  rcases mem_insert.mp hA with rfl | hA <;> rcases mem_insert.mp hB with rfl | hB
  · simp
  · simpa using mem_insert_of_mem hB
  · simpa using mem_insert_of_mem hA
  · exact mem_insert_of_mem (hG A hA B hB)

/-- A family at or below half without the empty row yields a family
strictly below half by adjoining it. -/
theorem strict_of_half_without_empty {G : Finset (Finset α)} (hG : UnionClosed G)
    (h0 : ∅ ∉ G) (hhalf : ∀ i, 2 * count G i ≤ G.card) :
    UnionClosed (insert ∅ G) ∧ ∀ i, 2 * count (insert ∅ G) i < (insert ∅ G).card := by
  refine ⟨unionClosed_insert_empty hG, fun i => ?_⟩
  rw [count_insert_empty, card_insert_of_notMem h0]
  exact Nat.lt_succ_of_le (hhalf i)

/-- The block cube of a family of blocks: all unions of subfamilies. -/
def blockCube (P : Finset (Finset α)) : Finset (Finset α) :=
  P.powerset.image fun Q => Q.biUnion id

variable {P : Finset (Finset α)}

private theorem block_eq {hP : (P : Set (Finset α)).PairwiseDisjoint id}
    {B C : Finset α} (hB : B ∈ P) (hC : C ∈ P) {b : α} (hbB : b ∈ B) (hbC : b ∈ C) :
    B = C := by
  by_contra hne
  exact disjoint_left.mp (hP hB hC hne) hbB hbC

theorem mem_biUnion_iff (hP : (P : Set (Finset α)).PairwiseDisjoint id)
    {Q : Finset (Finset α)} (hQ : Q ⊆ P) {B : Finset α} (hB : B ∈ P) {b : α} (hb : b ∈ B) :
    b ∈ Q.biUnion id ↔ B ∈ Q := by
  constructor
  · intro h
    obtain ⟨C, hCQ, hbC⟩ := mem_biUnion.mp h
    rwa [block_eq (hP := hP) hB (hQ hCQ) hb hbC]
  · intro h
    exact mem_biUnion.mpr ⟨B, h, hb⟩

theorem biUnion_injOn (hP : (P : Set (Finset α)).PairwiseDisjoint id)
    (hne : ∀ B ∈ P, B.Nonempty) :
    Set.InjOn (fun Q : Finset (Finset α) => Q.biUnion id) (P.powerset : Set _) := by
  intro Q hQ Q' hQ' h
  have hQ : Q ⊆ P := mem_powerset.mp hQ
  have hQ' : Q' ⊆ P := mem_powerset.mp hQ'
  ext B
  by_cases hB : B ∈ P
  · obtain ⟨b, hb⟩ := hne B hB
    rw [← mem_biUnion_iff hP hQ hB hb, ← mem_biUnion_iff hP hQ' hB hb]
    simp only at h
    rw [h]
  · exact ⟨fun h => absurd (hQ h) hB, fun h => absurd (hQ' h) hB⟩

theorem card_blockCube (hP : (P : Set (Finset α)).PairwiseDisjoint id)
    (hne : ∀ B ∈ P, B.Nonempty) : (blockCube P).card = 2 ^ P.card := by
  unfold blockCube
  rw [card_image_of_injOn (biUnion_injOn hP hne), card_powerset]

theorem unionClosed_blockCube : UnionClosed (blockCube P) := by
  intro A hA B hB
  obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hA
  obtain ⟨Q', hQ', rfl⟩ := mem_image.mp hB
  refine mem_image.mpr ⟨Q ∪ Q', ?_, ?_⟩
  · exact mem_powerset.mpr (union_subset (mem_powerset.mp hQ) (mem_powerset.mp hQ'))
  · exact union_biUnion

private theorem card_powerset_filter_mem {B : Finset α} (hB : B ∈ P) :
    2 * (P.powerset.filter fun Q => B ∈ Q).card = 2 ^ P.card := by
  have hsplit := card_filter_add_card_filter_not (s := P.powerset) (fun Q => B ∈ Q)
  rw [card_powerset] at hsplit
  have hbij : (P.powerset.filter fun Q => B ∉ Q).card =
      (P.powerset.filter fun Q => B ∈ Q).card := by
    refine card_bij (fun Q _ => insert B Q) ?_ ?_ ?_
    · intro Q hQ
      simp only [mem_filter, mem_powerset] at hQ ⊢
      exact ⟨insert_subset hB hQ.1, mem_insert_self B Q⟩
    · intro Q hQ Q' hQ' h
      simp only [mem_filter] at hQ hQ'
      rw [← erase_insert hQ.2, ← erase_insert hQ'.2, h]
    · intro Q hQ
      simp only [mem_filter, mem_powerset] at hQ
      refine ⟨Q.erase B, ?_, insert_erase hQ.2⟩
      simp only [mem_filter, mem_powerset]
      exact ⟨(erase_subset B Q).trans hQ.1, notMem_erase B Q⟩
  omega

/-- Every point of a block lies in exactly half of the block cube. -/
theorem two_mul_count_blockCube (hP : (P : Set (Finset α)).PairwiseDisjoint id)
    (hne : ∀ B ∈ P, B.Nonempty) {B : Finset α} (hB : B ∈ P) {b : α} (hb : b ∈ B) :
    2 * count (blockCube P) b = (blockCube P).card := by
  rw [card_blockCube hP hne, ← card_powerset_filter_mem hB]
  congr 1
  unfold count blockCube
  rw [filter_image]
  rw [card_image_of_injOn]
  · congr 1
    ext Q
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hQ, h⟩
      exact ⟨hQ, (mem_biUnion_iff hP hQ hB hb).mp h⟩
    · rintro ⟨hQ, h⟩
      exact ⟨hQ, (mem_biUnion_iff hP hQ hB hb).mpr h⟩
  · exact (biUnion_injOn hP hne).mono (by
      intro Q hQ
      exact (mem_filter.mp hQ).1)

end Frankl.Tight
