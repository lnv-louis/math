/- ShellGen.lean (Theorem S of `../CORES.md`).
Lines 6–4968 below are `MixedFull.lean` (the public `lean/MixedFull.lean` next to `SHELL.md`)
verbatim, with its provenance and licence header (Apache License 2.0 parts: see `NOTICE`, `LICENSE`).
New: namespace `ShellGen` at the end (`fibre_count`, `shell_general`, `shell_single`). -/

/-
# Theorem 6 (Erdős #274, Herzog–Schönheim): the {2,3,5} shell theorem

Main results: `K235.k235` (Theorem 6) and `K235.k235_subcase` (no core-free coset partition of
a non-solvable `G` with distinct indices). See `../SHELL.md` and `README.md`.

## Provenance and licence

This single file has three kinds of content.

1. **Menon's code, Apache License 2.0.** Every section from `-- ===== Defs.lean =====` through
   the end of `-- ===== KnownCases/Solvable/CoveringWeights.lean =====` is from
   github.com/Jostamon/erdos274-hs-solvable (Murali Menon), commit
   d701decf37c225a3e5326fade4bd92121b1f93d4, one source file per `=====` marker, each with its
   original copyright header. Changes made: the `module`, `import` and `public import` lines
   are removed (the Mathlib imports are collected above); `@[expose] public section` is
   replaced by `section`; and two patches for Mathlib at Lean v4.33.1:
   * `FiniteGroup/SolvablePrimeNormalChain.lean`: the call to `Subgroup.card_lt_of_lt` (not
     in this Mathlib) is replaced by a short argument from `Subgroup.one_lt_index_of_ne_top`
     and `Subgroup.card_mul_index`;
   * `KnownCases/Solvable/OrbitUnionBound.lean`: `IsConcreteLE.not_le_iff_exists` is replaced
     by `SetLike.not_le_iff_exists`.
   Menon's `Defs.lean` in turn adapts `Erdos274.Group.ExactCovering` from
   google-deepmind/formal-conjectures (Apache License 2.0).
2. **Adapted from Menon (Apache License 2.0).** In namespace `ShellCore`, section
   `SunQuotient`: `sun_bound`, `W_up_heads_family_le'` and `W_up_heads_nonUniv_le'` restate
   Menon's `QuotientShadow.divisorMass_le_ncard_shadows`, `SevenJoin.W_up_heads_family_le`
   and `SevenJoin.W_up_heads_nonUniv_le` with the hypothesis `[IsSolvable (G ⧸ F)]` in place of
   `[IsSolvable G]`. The proofs are his, apart from that change.
3. **New.** Namespace `ShellCore`, section `Chain` (the product chain bound for shifts of an
   up-set), and namespace `K235` (the weight lemmas over `ℕ^{2,3,5}`, fibre separation and the
   assembly of Theorem 6).

See `NOTICE`.
-/

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.UpperLower.Closure


-- ===== Defs.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



-- Definitions adapted from `FormalConjectures/ErdosProblems/274.lean` in
-- google-deepmind/formal-conjectures (Apache 2.0).

/-!
# Exact coverings of a group by cosets

The basic definition underlying Erdős problem 274 (the Herzog–Schönheim
conjecture): a partition of a group into finitely many left cosets.  The
conjecture itself is stated in `Erdos274`, and its known special
cases are proved in the sibling modules.

## Main definitions

* `Erdos274.Group.ExactCovering`: a partition of `G` into left cosets.

## References

* [erdosproblems.com/274](https://www.erdosproblems.com/274)
* [Wikipedia](https://en.wikipedia.org/wiki/Herzog%E2%80%93Sch%C3%B6nheim_conjecture)
-/

section

open scoped Pointwise

namespace Erdos274

/-- An exact covering of a group `G` is a finite collection of subgroups `{H_1, ..., H_k}` and
representative `{g_1, ..., g_k}` such that the cosets `g_iH_i` are pairwise disjoint and their
union covers `G`.

Field for field (names, types and order) this is the upstream
`Erdos274.Group.ExactCovering` of formal-conjectures, so every statement about it here is a
statement about the upstream structure.  The `nonempty` field is automatic for subgroups
(`OneMemClass.coe_nonempty`) and is kept only for that match. -/
structure Group.ExactCovering (G : Type*) [Group G] (ι : Type*) [Fintype ι] where
  /-- The subgroups whose cosets form the partition. -/
  parts : ι → Subgroup G
  /-- A representative for each coset. -/
  reps : ι → G
  /-- Each part is nonempty (automatic for a subgroup; present upstream). -/
  nonempty (i : ι) : (parts i : Set G).Nonempty
  disjoint : (Set.univ (α := ι)).PairwiseDisjoint fun i ↦ reps i • (parts i : Set G)
  covers : ⋃ i, reps i • (parts i : Set G) = Set.univ

namespace Group.ExactCovering

variable {G ι : Type*} [Group G] [Fintype ι] (P : Group.ExactCovering G ι)

/-- Every element of `G` lies in one of the cosets of an exact covering. -/
lemma exists_mem (x : G) : ∃ i, x ∈ P.reps i • (P.parts i : Set G) := by
  simpa [← Set.mem_iUnion] using P.covers ▸ Set.mem_univ x

end Group.ExactCovering

end Erdos274
end

-- ===== ExactCovering/Cells.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-!
# Finite cells of an exact covering

This module collects small cell and point-union APIs.  Their historical
namespaces (`NormaliserSlice`, `MassForm`, and `QuotientShadow`) are retained
so downstream proofs keep their existing interfaces.
-/

section

namespace Erdos274

open Finset
open scoped Pointwise

universe u v

namespace NormaliserSlice

variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable (C : Group.ExactCovering G ι)

/-- Two cells sharing a point are the same cell. -/
lemma eq_of_mem_cell {i j : ι} {x : G} (hi : x ∈ C.reps i • (C.parts i : Set G))
    (hj : x ∈ C.reps j • (C.parts j : Set G)) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (C.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) hi hj

/-- A cell is closed under right multiplication by its subgroup. -/
lemma mul_mem_cell {i : ι} {x h : G} (hx : x ∈ C.reps i • (C.parts i : Set G))
    (hh : h ∈ C.parts i) : x * h ∈ C.reps i • (C.parts i : Set G) := by
  rw [mem_leftCoset_iff] at hx ⊢
  simpa [mul_assoc] using (C.parts i).mul_mem hx hh

end NormaliserSlice

namespace MassForm

variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι)

open Classical in
/-- The cell `gᵢ Hᵢ` as a finset. -/
noncomputable def cell (i : ι) : Finset G :=
  univ.filter fun x ↦ x ∈ C.reps i • (C.parts i : Set G)

lemma mem_cell {i : ι} {x : G} : x ∈ cell C i ↔ x ∈ C.reps i • (C.parts i : Set G) := by
  classical
  simp [cell]

lemma card_cell (i : ι) : (cell C i).card = Nat.card (C.parts i) := by
  classical
  unfold cell
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  change Nat.card ↑(C.reps i • (C.parts i : Set G)) = _
  rw [Set.natCard_smul_set]
  rfl

end MassForm

namespace QuotientShadow

variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι)

open Classical in
/-- The points of the cells of the parts in `T`. -/
noncomputable def ptsOf (T : Finset ι) : Finset G := T.biUnion (MassForm.cell C)

lemma card_ptsOf (T : Finset ι) : (ptsOf C T).card = ∑ i ∈ T, Nat.card (C.parts i) := by
  classical
  unfold ptsOf
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ MassForm.card_cell C i
  intro i _ j _ hij
  change Disjoint (MassForm.cell C i) (MassForm.cell C j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  exact hij (NormaliserSlice.eq_of_mem_cell C
    ((MassForm.mem_cell C).mp hxi) ((MassForm.mem_cell C).mp hxj))

end QuotientShadow

end Erdos274
end

-- ===== ExactCovering/Pieces.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-! # Exact-covering cells restricted to quotient cosets -/

section

namespace Erdos274

open Finset
open scoped Pointwise

universe u v

namespace NormaliserSlice

variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]

section Pieces

variable [Fintype G] (C : Group.ExactCovering G ι) (N : Subgroup G)

open Classical in
/-- The part `i` restricted to the left `N`-coset `δ`. -/
noncomputable def piece (i : ι) (δ : G ⧸ N) : Finset G :=
  univ.filter fun x ↦ x ∈ C.reps i • (C.parts i : Set G) ∧ (x : G ⧸ N) = δ

lemma mem_piece {i : ι} {δ : G ⧸ N} {x : G} :
    x ∈ piece C N i δ ↔ x ∈ C.reps i • (C.parts i : Set G) ∧ (x : G ⧸ N) = δ := by
  classical
  simp [piece]

/-- A point of a piece translates the piece onto `Hᵢ ⊓ N`. -/
lemma mem_piece_iff_of_mem {i : ι} {δ : G ⧸ N} {x₀ x : G}
    (h₀ : x₀ ∈ piece C N i δ) :
    x ∈ piece C N i δ ↔ x₀⁻¹ * x ∈ C.parts i ⊓ N := by
  rw [mem_piece] at h₀ ⊢
  obtain ⟨hc₀, hδ₀⟩ := h₀
  rw [mem_leftCoset_iff] at hc₀
  rw [mem_leftCoset_iff, Subgroup.mem_inf]
  constructor
  · rintro ⟨hc, hδ⟩
    refine ⟨?_, ?_⟩
    · have := (C.parts i).mul_mem ((C.parts i).inv_mem hc₀) hc
      simpa [mul_assoc] using this
    · exact QuotientGroup.eq.mp (hδ₀.trans hδ.symm)
  · rintro ⟨hH, hN⟩
    refine ⟨?_, ?_⟩
    · have := (C.parts i).mul_mem hc₀ hH
      simpa [mul_assoc] using this
    · rw [← hδ₀]
      exact (QuotientGroup.eq.mpr hN).symm

/-- A nonempty piece has exactly `|Hᵢ ⊓ N|` points. -/
lemma card_piece {i : ι} {δ : G ⧸ N} (hne : (piece C N i δ).Nonempty) :
    (piece C N i δ).card = Nat.card (C.parts i ⊓ N : Subgroup G) := by
  classical
  obtain ⟨x₀, h₀⟩ := hne
  have hset : piece C N i δ =
      (univ.filter fun y ↦ y ∈ C.parts i ⊓ N).image (x₀ * ·) := by
    ext x
    rw [mem_piece_iff_of_mem C N h₀, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨x₀⁻¹ * x, by simpa using hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [hset, Finset.card_image_of_injective _ (mul_right_injective x₀),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A piece has `|Hᵢ ⊓ N|` points if nonempty and none otherwise. -/
lemma card_piece_eq_ite (i : ι) (δ : G ⧸ N) [Decidable (piece C N i δ).Nonempty] :
    (piece C N i δ).card =
      if (piece C N i δ).Nonempty then Nat.card (C.parts i ⊓ N : Subgroup G) else 0 := by
  split_ifs with h
  · exact card_piece C N h
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]

/-- The pieces of a part, over all slices, have total size `|Hᵢ|`. -/
lemma sum_card_piece [Fintype (G ⧸ N)] (i : ι) :
    ∑ δ : G ⧸ N, (piece C N i δ).card = Nat.card (C.parts i) := by
  classical
  let cellF := MassForm.cell C i
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := cellF) (t := (univ : Finset (G ⧸ N))) (f := fun x : G ↦ (x : G ⧸ N))
    (fun _ _ ↦ Finset.mem_univ _)
  have hcell : cellF.card = Nat.card (C.parts i) := MassForm.card_cell C i
  rw [← hcell, hfib]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  congr 1
  ext x
  simp [cellF, piece, MassForm.cell]

/-- `|Hᵢ| = |Hᵢ ⊓ N| · (number of slices met)`. -/
lemma card_eq_mul_ncard_hits (i : ι) :
    Nat.card (C.parts i) =
      Nat.card (C.parts i ⊓ N : Subgroup G) * {δ : G ⧸ N | (piece C N i δ).Nonempty}.ncard := by
  classical
  have : Fintype (G ⧸ N) := Fintype.ofFinite _
  rw [← sum_card_piece C N i]
  simp_rw [card_piece_eq_ite C N i]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext δ
  simp

/-- The number of slices met by a part is at most `[G : N]`. -/
lemma ncard_hits_le_index (i : ι) :
    {δ : G ⧸ N | (piece C N i δ).Nonempty}.ncard ≤ N.index := by
  have : Finite (G ⧸ N) := by infer_instance
  calc {δ : G ⧸ N | (piece C N i δ).Nonempty}.ncard ≤ (Set.univ : Set (G ⧸ N)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
    _ = N.index := by rw [Set.ncard_univ]; rfl

end Pieces

end NormaliserSlice

end Erdos274
end

-- ===== Counting/FiniteFibers.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-! # Counting finite sets by fibres of a map -/

section

namespace Erdos274

open scoped BigOperators

/-- Count a finite set by its fibres under a labelling map. -/
lemma ncard_eq_sum_set_fibers {α β : Type*} [Finite α] [Fintype β]
    (S : Set α) (f : α → β) :
    S.ncard = ∑ b : β, (S ∩ {a | f a = b}).ncard := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Set.ncard_eq_toFinset_card' S,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext a
  simp

end Erdos274
end

-- ===== Arithmetic/DivisorMass.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-!
# Totient bounds for the Herzog–Schönheim conjecture, abelian case

Two arithmetic ingredients of the Berger–Felzenbaum–Fraenkel argument
(see `docs/erdos274/known-cases/BLUEPRINT.md`):

* `Erdos274.le_mul_totient`: if every prime factor of `d` is at most `M`,
  then `d ≤ M * φ(d)`;
* `Erdos274.sum_totient_biUnion_le`: regrouping a totient sum over the
  divisors of the numbers `m j * p ^ a j` (with `p ∤ m j`) by `p`-free part.
-/

section

namespace Erdos274

open Finset

/-- All positive divisors of at least one member of `R`. -/
def divisorClosure (R : Finset ℕ) : Finset ℕ := R.biUnion Nat.divisors

/-- Totient mass of a finite set of natural numbers. -/
def mass (S : Finset ℕ) : ℕ := ∑ d ∈ S, d.totient

/-- Divisor mass of a finite set of sizes. -/
def divisorMass (R : Finset ℕ) : ℕ := mass (divisorClosure R)

/-- Blueprint notation for divisor mass. -/
abbrev μ : Finset ℕ → ℕ := divisorMass

@[simp] lemma divisorClosure_empty : divisorClosure ∅ = ∅ := by
  simp [divisorClosure]

@[simp] lemma mass_empty : mass ∅ = 0 := by simp [mass]

@[simp] lemma divisorMass_empty : divisorMass ∅ = 0 := by simp [divisorMass]

@[simp] lemma divisorClosure_singleton (m : ℕ) :
    divisorClosure {m} = m.divisors := by simp [divisorClosure]

/-- Gauss's totient identity says that a singleton size has mass equal to
that size. -/
@[simp] lemma divisorMass_singleton (m : ℕ) : divisorMass {m} = m := by
  simp [divisorMass, mass, Nat.sum_totient]

/-- The scaling identity for a singleton family. -/
lemma divisorMass_mul_singleton (k m : ℕ) :
    divisorMass {k * m} = k * divisorMass {m} := by simp

/-- Divisor closure is monotone. -/
lemma divisorClosure_mono {R T : Finset ℕ} (hRT : R ⊆ T) :
    divisorClosure R ⊆ divisorClosure T := by
  intro d hd
  obtain ⟨m, hmR, hdm⟩ := Finset.mem_biUnion.mp hd
  exact Finset.mem_biUnion.mpr ⟨m, hRT hmR, hdm⟩

/-- Totient mass is monotone under inclusion. -/
lemma mass_mono {S T : Finset ℕ} (hST : S ⊆ T) : mass S ≤ mass T := by
  exact Finset.sum_le_sum_of_subset hST

/-- Divisor mass is monotone under inclusion of size sets. -/
lemma divisorMass_mono {R T : Finset ℕ} (hRT : R ⊆ T) :
    divisorMass R ≤ divisorMass T :=
  mass_mono (divisorClosure_mono hRT)

/-- Totient mass is subadditive over a union. -/
lemma mass_union_le (S T : Finset ℕ) : mass (S ∪ T) ≤ mass S + mass T := by
  classical
  have hdis : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have hunion : S ∪ T = S ∪ (T \ S) := by ext x; simp
  rw [mass, hunion, Finset.sum_union hdis, mass, mass]
  exact Nat.add_le_add_left
    (Finset.sum_le_sum_of_subset (show T \ S ⊆ T from Finset.sdiff_subset)) _

/-- Splitting a set into a difference and an intersection splits its mass. -/
lemma mass_sdiff_add_mass_inter (S T : Finset ℕ) :
    mass (S \ T) + mass (S ∩ T) = mass S := by
  classical
  rw [mass, mass, mass, ← Finset.sum_union (Finset.disjoint_sdiff_inter S T),
    Finset.sdiff_union_inter]

/-- Inclusion–exclusion for totient mass. -/
lemma mass_union_add_mass_inter (S T : Finset ℕ) :
    mass (S ∪ T) + mass (S ∩ T) = mass S + mass T := by
  classical
  simp only [mass]
  exact Finset.sum_union_inter

/-- Totient mass is subadditive over a finite indexed union. -/
lemma mass_biUnion_le {I : Type*} (s : Finset I)
    (F : I → Finset ℕ) : mass (s.biUnion F) ≤ ∑ i ∈ s, mass (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (mass_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Divisor closure turns a union of size sets into a union. -/
lemma divisorClosure_union (R T : Finset ℕ) :
    divisorClosure (R ∪ T) = divisorClosure R ∪ divisorClosure T := by
  ext d
  simp [divisorClosure, or_and_right, exists_or]

/-- Divisor mass is subadditive over a union of size sets. -/
lemma divisorMass_union_le (R T : Finset ℕ) :
    divisorMass (R ∪ T) ≤ divisorMass R + divisorMass T := by
  rw [divisorMass, divisorClosure_union]
  exact mass_union_le _ _

/-- Divisor mass over a union splits off the unshared part exactly. -/
lemma mass_union_eq (S T : Finset ℕ) : mass (S ∪ T) = mass S + mass (T \ S) := by
  classical
  rw [mass, show S ∪ T = S ∪ (T \ S) from by ext x; simp,
    Finset.sum_union Finset.disjoint_sdiff, mass, mass]

/-- Two divisor sets intersect in the divisors of the gcd. -/
lemma divisors_inter_divisors {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a.divisors ∩ b.divisors = (Nat.gcd a b).divisors := by
  ext d
  simp only [Finset.mem_inter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  have hg : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  tauto

/-- The divisor closure of an image of a finset. -/
lemma divisorClosure_image {α : Type*} (s : Finset α) (f : α → ℕ) :
    divisorClosure (s.image f) = s.biUnion fun j ↦ (f j).divisors := by
  classical
  ext d
  simp [divisorClosure]

/-- Intersecting one divisor set with a divisor closure yields the closure
of the gcds. -/
lemma divisors_inter_divisorClosure {m : ℕ} (hm : m ≠ 0) {R : Finset ℕ}
    (hR : ∀ r ∈ R, r ≠ 0) :
    m.divisors ∩ divisorClosure R = divisorClosure (R.image (Nat.gcd m)) := by
  classical
  ext d
  simp only [Finset.mem_inter, divisorClosure, Finset.mem_biUnion,
    Finset.mem_image]
  constructor
  · rintro ⟨hdm, r, hr, hdr⟩
    refine ⟨Nat.gcd m r, ⟨r, hr, rfl⟩, Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hdm).1 (Nat.mem_divisors.mp hdr).1,
        Nat.gcd_ne_zero_left hm⟩⟩
  · rintro ⟨g, ⟨r, hr, rfl⟩, hdg⟩
    have hdvd := (Nat.mem_divisors.mp hdg).1
    exact ⟨Nat.mem_divisors.mpr ⟨hdvd.trans (Nat.gcd_dvd_left m r), hm⟩,
      r, hr, Nat.mem_divisors.mpr ⟨hdvd.trans (Nat.gcd_dvd_right m r), hR r hr⟩⟩

/-- Inserting a size `m` adds mass `m` and double-counts exactly the mass of
the gcds with the existing sizes: `μ(insert m R) + μ(gcd m '' R) = m + μ(R)`. -/
lemma divisorMass_insert_add_image_gcd {m : ℕ} (hm : m ≠ 0)
    {R : Finset ℕ} (hR : ∀ r ∈ R, r ≠ 0) :
    divisorMass (insert m R) + divisorMass (R.image (Nat.gcd m)) =
      m + divisorMass R := by
  classical
  have hclos : divisorClosure (insert m R) = m.divisors ∪ divisorClosure R := by
    simp [divisorClosure, Finset.biUnion_insert]
  have hGauss : mass m.divisors = m := by
    simpa [divisorMass] using divisorMass_singleton m
  simp only [divisorMass]
  rw [hclos, ← divisors_inter_divisorClosure hm hR]
  have h := mass_union_add_mass_inter m.divisors (divisorClosure R)
  omega

/-- **The scaling identity** `μ(kR) = k·μ(R)` (Sun 2004, Lemma 3.1; first
observed by Berger–Felzenbaum–Fraenkel). Auxiliary form with an explicit
cardinality fuel for the strong induction. -/
private lemma divisorMass_image_mul_aux {k : ℕ} (hk : k ≠ 0) :
    ∀ n (R : Finset ℕ), R.card ≤ n → (∀ r ∈ R, r ≠ 0) →
      divisorMass (R.image (k * ·)) = k * divisorMass R := by
  classical
  intro n
  induction n with
  | zero =>
      intro R hcard _
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)]
      simp
  | succ n ih =>
      intro R hcard hR
      rcases R.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
      · simp
      set R' := R.erase m with hR'_def
      have hinsert : R = insert m R' := (Finset.insert_erase hm).symm
      have hcard' : R'.card ≤ n := by
        have h1 : R.card = R'.card + 1 :=
          (Finset.card_erase_add_one hm).symm
        omega
      have hR'0 : ∀ r ∈ R', r ≠ 0 := fun r hr ↦ hR r (Finset.erase_subset _ _ hr)
      have hm0 : m ≠ 0 := hR m hm
      -- The three smaller families the induction consumes.
      have hgcd0 : ∀ r ∈ R'.image (Nat.gcd m), r ≠ 0 := by
        rintro r hr
        obtain ⟨r', -, rfl⟩ := Finset.mem_image.mp hr
        exact Nat.gcd_ne_zero_left hm0
      have hgcdcard : (R'.image (Nat.gcd m)).card ≤ n :=
        le_trans Finset.card_image_le hcard'
      have hkR'0 : ∀ r ∈ R'.image (k * ·), r ≠ 0 := by
        rintro r hr
        obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
        exact Nat.mul_ne_zero hk (hR'0 r' hr')
      -- The gcd family commutes with scaling.
      have hgcd_image : (R'.image (k * ·)).image (Nat.gcd (k * m)) =
          (R'.image (Nat.gcd m)).image (k * ·) := by
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun r _ ↦ Nat.gcd_mul_left k m r
      -- Insert identities at the unscaled and scaled levels.
      have h1 := divisorMass_insert_add_image_gcd hm0 hR'0
      have h2 := divisorMass_insert_add_image_gcd
        (Nat.mul_ne_zero hk hm0) hkR'0
      rw [hgcd_image, ih _ hcard' hR'0, ih _ hgcdcard hgcd0] at h2
      -- Combine: multiply the unscaled identity by `k` and cancel.
      have h1k : k * divisorMass (insert m R') +
          k * divisorMass (R'.image (Nat.gcd m)) =
            k * m + k * divisorMass R' := by
        have := congrArg (k * ·) h1
        simpa [mul_add] using this
      rw [hinsert, Finset.image_insert]
      omega

/-- **The scaling identity** `μ(kR) = k·μ(R)` for a finite family of nonzero
sizes (Sun 2004, Lemma 3.1). -/
theorem divisorMass_image_mul {k : ℕ} (hk : k ≠ 0) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r ≠ 0) :
    divisorMass (R.image (k * ·)) = k * divisorMass R :=
  divisorMass_image_mul_aux hk R.card R le_rfl hR

/-- **The fiber assembly inequality**, an abstraction of the divisor-mass
manipulation in the inductive step of Sun's proof of his Theorem 3.1 (Sun
2004; cf. Berger–Felzenbaum–Fraenkel 1987, Lemma IV, which Sun's Remark 3.2
identifies with the pyramidal, `H = {e}` case of that theorem):
sizes `W j` are distributed over `p` fibers; a crossing index
(`j ∈ cross`) has `W j = p * w j` and appears in every fiber, any other index
has `W j = w j` and appears in at least one fiber.  Then the divisor mass of
the `W j` is at most the sum over fibers of the divisor masses of the local
`w j` families. -/
theorem mass_biUnion_le_sum_mass_fiber {κ γ : Type*} [Fintype κ] [Fintype γ]
    {p : ℕ} (hp : p ≠ 0) (hγ : Fintype.card γ = p)
    (w W : κ → ℕ) (hw0 : ∀ j, w j ≠ 0)
    (J : γ → Finset κ) (cross : Finset κ)
    (hcrossW : ∀ j ∈ cross, W j = p * w j)
    (hlocalW : ∀ j ∉ cross, W j = w j)
    (hcrossJ : ∀ j ∈ cross, ∀ c, j ∈ J c)
    (hallJ : ∀ j : κ, ∃ c, j ∈ J c) :
    mass (Finset.univ.biUnion fun j ↦ (W j).divisors) ≤
      ∑ c : γ, mass ((J c).biUnion fun j ↦ (w j).divisors) := by
  classical
  set A : Finset ℕ := cross.biUnion fun j ↦ (w j).divisors with hA
  set C : Finset ℕ := cross.biUnion fun j ↦ (W j).divisors with hC
  set B : γ → Finset ℕ := fun c ↦ ((J c) \ cross).biUnion fun j ↦ (w j).divisors
    with hB
  have hAC : A ⊆ C := by
    intro d hd
    obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp hd
    refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
    rw [Nat.mem_divisors] at hdj ⊢
    refine ⟨?_, ?_⟩
    · rw [hcrossW j hj]
      exact hdj.1.trans (dvd_mul_left _ _)
    · rw [hcrossW j hj]
      exact Nat.mul_ne_zero hp (hw0 j)
  -- Scaling: the crossing sizes contribute `p` times their fiber mass.
  have hCA : mass C = p * mass A := by
    have h2 : cross.image W = (cross.image w).image (p * ·) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun j hj ↦ hcrossW j hj
    calc mass C = divisorMass (cross.image W) := by
          rw [divisorMass, divisorClosure_image, hC]
      _ = divisorMass ((cross.image w).image (p * ·)) := by rw [h2]
      _ = p * divisorMass (cross.image w) := by
          refine divisorMass_image_mul hp _ ?_
          rintro r hr
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
          exact hw0 j
      _ = p * mass A := by rw [divisorMass, divisorClosure_image, hA]
  -- Each fiber's family dominates the crossing part plus its local part.
  have hsub : ∀ c, A ∪ B c ⊆ (J c).biUnion fun j ↦ (w j).divisors := by
    intro c d hd
    rcases Finset.mem_union.mp hd with hdA | hdB
    · obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp hdA
      exact Finset.mem_biUnion.mpr ⟨j, hcrossJ j hj c, hdj⟩
    · obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp hdB
      exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_sdiff.mp hj).1, hdj⟩
  -- The crossing closure and the local parts cover all divisors of the `W j`.
  have hcover : Finset.univ.biUnion (fun j ↦ (W j).divisors) ⊆
      C ∪ Finset.univ.biUnion B := by
    intro d hd
    obtain ⟨j, -, hdj⟩ := Finset.mem_biUnion.mp hd
    by_cases hj : j ∈ cross
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, hdj⟩)
    · obtain ⟨c, hc⟩ := hallJ j
      rw [hlocalW j hj] at hdj
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨c, Finset.mem_univ c, Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_sdiff.mpr ⟨hc, hj⟩, hdj⟩⟩)
  have hsdiff : (Finset.univ.biUnion B) \ C ⊆
      Finset.univ.biUnion fun c ↦ B c \ A := by
    intro d hd
    obtain ⟨hdB, hdC⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp hdB
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
      Finset.mem_sdiff.mpr ⟨hc, fun hdA ↦ hdC (hAC hdA)⟩⟩
  calc mass (Finset.univ.biUnion fun j ↦ (W j).divisors)
      ≤ mass (C ∪ Finset.univ.biUnion B) := mass_mono hcover
    _ = mass C + mass ((Finset.univ.biUnion B) \ C) := mass_union_eq _ _
    _ ≤ p * mass A + mass (Finset.univ.biUnion fun c ↦ B c \ A) := by
        rw [hCA]
        exact Nat.add_le_add_left (mass_mono hsdiff) _
    _ ≤ p * mass A + ∑ c : γ, mass (B c \ A) :=
        Nat.add_le_add_left (mass_biUnion_le _ _) _
    _ = ∑ c : γ, (mass A + mass (B c \ A)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hγ,
          smul_eq_mul]
    _ = ∑ c : γ, mass (A ∪ B c) :=
        Finset.sum_congr rfl fun c _ ↦ (mass_union_eq A (B c)).symm
    _ ≤ ∑ c : γ, mass ((J c).biUnion fun j ↦ (w j).divisors) :=
        Finset.sum_le_sum fun c _ ↦ mass_mono (hsub c)

/-- If every prime factor of `d` is at most `M`, then `d ≤ M * φ(d)`.
Induction on the largest prime factor `q` of `d`: writing `d = q ^ e * d'`
with `q ∤ d'`, the totient is multiplicative and `d' ≤ (q - 1) * φ(d')`. -/
theorem le_mul_totient :
    ∀ {d : ℕ}, 0 < d → ∀ {M : ℕ}, 1 ≤ M →
      (∀ q ∈ d.primeFactors, q ≤ M) → d ≤ M * d.totient := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd M hM hfac
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with h1 | h1
    · simpa [← h1] using hM
    -- `d ≥ 2`: split off the largest prime factor `q`.
    obtain ⟨q, hq_mem, hq_max⟩ :=
      Finset.exists_max_image d.primeFactors id
        ⟨d.minFac, Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega), d.minFac_dvd, hd.ne'⟩⟩
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq_mem
    set e := d.factorization q with he
    set d' := d / q ^ e with hd'
    have hsplit : q ^ e * d' = d := Nat.ordProj_mul_ordCompl_eq_self d q
    have hd'pos : 0 < d' := Nat.ordCompl_pos q hd.ne'
    have hqe : 0 < e := hq.factorization_pos_of_dvd hd.ne' hqd
    have hd'lt : d' < d :=
      Nat.div_lt_self hd (Nat.one_lt_pow hqe.ne' hq.one_lt)
    -- Prime factors of `d'` are `< q`, hence `≤ q - 1`.
    have hfac' : ∀ r ∈ d'.primeFactors, r ≤ q - 1 := by
      intro r hr
      obtain ⟨hrp, hrd', -⟩ := Nat.mem_primeFactors.mp hr
      have hd'd : d' ∣ d := Nat.ordCompl_dvd d q
      have hrd : r ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, hrd'.trans hd'd, hd.ne'⟩
      have hrq : r ≠ q := by
        rintro rfl
        exact Nat.not_dvd_ordCompl hq hd.ne' hrd'
      have := hq_max r hrd
      simp only [id] at this
      omega
    have hIH : d' ≤ (q - 1) * d'.totient :=
      ih d' hd'lt hd'pos (by have := hq.two_le; omega) hfac'
    -- Assemble: `d = q^e * d' ≤ q^e * (q-1) * φ(d') = q * φ(d) ≤ M * φ(d)`.
    have htot : d.totient = q ^ (e - 1) * (q - 1) * d'.totient := by
      rw [← hsplit, Nat.totient_mul
        (Nat.Coprime.pow_left e (Nat.coprime_ordCompl hq hd.ne')),
        Nat.totient_prime_pow hq hqe]
    calc d = q ^ e * d' := hsplit.symm
      _ ≤ q ^ e * ((q - 1) * d'.totient) := Nat.mul_le_mul_left _ hIH
      _ = q * (q ^ (e - 1) * (q - 1) * d'.totient) := by
          rw [show q ^ e = q * q ^ (e - 1) from by
            rw [← pow_succ', Nat.sub_add_cancel hqe]]
          ring
      _ = q * d.totient := by rw [htot]
      _ ≤ M * d.totient := Nat.mul_le_mul_right _ (hfac q hq_mem)

variable {κ : Type*} [Fintype κ]

/-- Regrouping a totient sum over divisors by `p`-free parts: with `p ∤ m j`,
the totient sum over all divisors of the numbers `m j * p ^ a j` is at most
the totient sum over divisors `d'` of the `m j`, each weighted by `p ^ A(d')`
where `A(d')` is the largest `a j` among indices with `d' ∣ m j`. -/
theorem sum_totient_biUnion_le {p : ℕ} (hp : p.Prime) (m a : κ → ℕ)
    (hm : ∀ j, ¬ p ∣ m j) (hm0 : ∀ j, 0 < m j) :
    ∑ d ∈ univ.biUnion fun j ↦ (m j * p ^ a j).divisors, d.totient ≤
      ∑ d' ∈ univ.biUnion fun j ↦ (m j).divisors,
        d'.totient * p ^ ((univ.filter fun j ↦ d' ∣ m j).sup a) := by
  classical
  set D : Finset ℕ := univ.biUnion fun j ↦ (m j * p ^ a j).divisors with hD
  set D' : Finset ℕ := univ.biUnion fun j ↦ (m j).divisors with hD'
  set ψ : ℕ → ℕ := fun d ↦ ordCompl[p] d with hψ
  -- Membership unpacking: any `d ∈ D` has `p`-free part dividing some `m j`
  -- and `p`-exponent at most the corresponding `a j`.
  have hkey : ∀ d ∈ D, ∃ j, ψ d ∣ m j ∧ d.factorization p ≤ a j := by
    intro d hd
    obtain ⟨j, -, hdj⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp hdj
    refine ⟨j, ?_, ?_⟩
    · have h1 := Nat.ordCompl_dvd_ordCompl_of_dvd hdvd p
      rwa [Nat.ordCompl_mul, Nat.ordCompl_self_pow hp,
        show ordCompl[p] (m j) = m j by
          simp [Nat.factorization_eq_zero_of_not_dvd (hm j)], mul_one] at h1
    · have h2 := (Nat.factorization_le_iff_dvd
        (Nat.pos_of_mem_divisors hdj).ne' hne).mpr hdvd
      have h3 := Finsupp.le_def.mp h2 p
      rwa [Nat.factorization_mul (hm0 j).ne' (pow_ne_zero _ hp.pos.ne'),
        hp.factorization_pow, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (hm j), Finsupp.single_eq_same,
        zero_add] at h3
  have hmaps : ∀ d ∈ D, ψ d ∈ D' := fun d hd ↦ by
    obtain ⟨j, hj, -⟩ := hkey d hd
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Nat.mem_divisors.mpr ⟨hj, (hm0 j).ne'⟩⟩
  -- Fiber the sum over the `p`-free part.
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun d ↦ d.totient)]
  refine Finset.sum_le_sum fun d' hd' ↦ ?_
  set A := (univ.filter fun j ↦ d' ∣ m j).sup a with hA
  have hd'p : ¬ p ∣ d' := by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hd'
    exact fun hdvd ↦ hm j (hdvd.trans (Nat.mem_divisors.mp hj).1)
  -- Reindex the fiber by the `p`-exponent.
  have hfib : ∀ d ∈ D.filter fun d ↦ ψ d = d', d' * p ^ d.factorization p = d := by
    intro d hd
    obtain ⟨-, hdψ⟩ := Finset.mem_filter.mp hd
    rw [← hdψ, hψ, mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self d p
  have hinj : ∀ x ∈ D.filter fun d ↦ ψ d = d', ∀ y ∈ D.filter fun d ↦ ψ d = d',
      x.factorization p = y.factorization p → x = y := fun x hx y hy hxy ↦ by
    rw [← hfib x hx, ← hfib y hy, hxy]
  calc ∑ d ∈ D.filter (fun d ↦ ψ d = d'), d.totient
      = ∑ c ∈ (D.filter fun d ↦ ψ d = d').image fun d ↦ d.factorization p,
          (d' * p ^ c).totient := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun d hd ↦ by rw [hfib d hd]
    _ ≤ ∑ c ∈ Finset.range (A + 1), (d' * p ^ c).totient := by
        refine Finset.sum_le_sum_of_subset fun c hc ↦ ?_
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hdD, -⟩ := Finset.mem_filter.mp hd
        obtain ⟨j, hj1, hj2⟩ := hkey d hdD
        have : d.factorization p ≤ A := by
          refine le_trans hj2 (Finset.le_sup ?_)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            (Finset.mem_filter.mp hd).2 ▸ hj1⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le this)
    _ = d'.totient * ∑ c ∈ Finset.range (A + 1), (p ^ c).totient := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        exact Nat.totient_mul
          (Nat.Coprime.pow_right c ((hp.coprime_iff_not_dvd.mpr hd'p).symm))
    _ = d'.totient * p ^ A := by
        congr 1
        have := Nat.sum_totient (p ^ A)
        rwa [Nat.divisors_prime_pow hp, Finset.sum_map] at this

end Erdos274
end

-- ===== FiniteGroup/PrimeNormalChain.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-! Prime-index normal chains of subgroups. -/

section

namespace Subgroup

universe u v

/-- A chain from `H` to `⊥` whose successive inclusions are normal and have
prime relative index. Normality is deliberately relative to the preceding
subgroup, not to the original ambient group. -/
inductive PrimeNormalChain {G : Type u} [Group G] : Subgroup G → Prop
  | bot : PrimeNormalChain ⊥
  | step {H K : Subgroup G} (hKH : K ≤ H)
      (hnormal : (K.subgroupOf H).Normal) (hprime : (K.relIndex H).Prime)
      (tail : PrimeNormalChain K) : PrimeNormalChain H

namespace PrimeNormalChain

/-- Transport a prime-normal chain through an injective homomorphism. -/
theorem map {G : Type u} {G' : Type v} [Group G] [Group G']
    {H : Subgroup G} (c : PrimeNormalChain H) (f : G →* G')
    (hf : Function.Injective f) : PrimeNormalChain (H.map f) := by
  induction c with
  | bot => simpa using (PrimeNormalChain.bot : PrimeNormalChain (⊥ : Subgroup G'))
  | @step H K hKH hn hp tail ih =>
      refine PrimeNormalChain.step (map_mono hKH) ?_ ?_ ih
      · constructor
        intro x hx y
        obtain ⟨x0, hxK, hx⟩ := hx
        obtain ⟨y0, hyH, hy⟩ := y.property
        change (y : G') * (x : G') * (y : G')⁻¹ ∈ Subgroup.map f K
        refine ⟨y0 * x0 * y0⁻¹,
          hn.conj_mem ⟨x0, hKH hxK⟩ hxK ⟨y0, hyH⟩, ?_⟩
        rw [map_mul, map_mul, map_inv, hx, hy]
        rfl
      · simpa [Subgroup.relIndex_map_map_of_injective K H hf] using hp

/-- Regard a chain in the abstract group `H` as a chain ending at the
ambient subgroup `H`. -/
theorem map_subtype {G : Type u} [Group G] (H : Subgroup G)
    (c : PrimeNormalChain (⊤ : Subgroup H)) : PrimeNormalChain H := by
  have he : Subgroup.map H.subtype ⊤ = H := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩
  rw [← he]
  exact c.map H.subtype H.subtype_injective

/-- Restrict a chain ending at the subgroup `H` to a chain filling the whole
group `H`. -/
theorem comap_subtype {G : Type u} [Group G] {H : Subgroup G}
    (c : PrimeNormalChain H) : PrimeNormalChain (⊤ : Subgroup H) := by
  induction c with
  | bot =>
      have hbot : (⊤ : Subgroup (⊥ : Subgroup G)) = ⊥ := by
        ext x
        obtain ⟨x, hx⟩ := x
        simp [Subgroup.mem_bot, Subtype.ext_iff, Subgroup.mem_bot.mp hx]
      rw [hbot]
      exact PrimeNormalChain.bot
  | @step H K hKH hnormal hprime tail ih =>
      have hmap := ih.map (Subgroup.inclusion hKH)
        (Subgroup.inclusion_injective hKH)
      have htop : (⊤ : Subgroup K).map (Subgroup.inclusion hKH) =
          K.subgroupOf H := by
        ext x
        constructor
        · rintro ⟨y, -, rfl⟩
          exact y.property
        · intro hx
          exact ⟨⟨(x : G), hx⟩, Subgroup.mem_top _, rfl⟩
      rw [htop] at hmap
      refine PrimeNormalChain.step le_top ?_ ?_ hmap
      · exact hnormal.comap (⊤ : Subgroup H).subtype
      · rw [Subgroup.relIndex_top_right]
        exact hprime

/-- A chain ending at a nontrivial subgroup starts with a step. -/
theorem exists_step_of_ne_bot {G : Type u} [Group G] {H : Subgroup G}
    (c : PrimeNormalChain H) (h : H ≠ ⊥) :
    ∃ K, K ≤ H ∧ (K.subgroupOf H).Normal ∧ (K.relIndex H).Prime ∧
      PrimeNormalChain K := by
  cases c with
  | bot => exact absurd rfl h
  | step hKH hnormal hprime tail => exact ⟨_, hKH, hnormal, hprime, tail⟩

end PrimeNormalChain

/-- A subgroup whose copy inside `⊤` is normal is normal. -/
lemma normal_of_normal_subgroupOf_top {G : Type u} [Group G] {L : Subgroup G}
    (h : (L.subgroupOf ⊤).Normal) : L.Normal := by
  constructor
  intro x hx y
  have := h.conj_mem ⟨x, Subgroup.mem_top x⟩
    (by simpa [Subgroup.mem_subgroupOf] using hx) ⟨y, Subgroup.mem_top y⟩
  simpa [Subgroup.mem_subgroupOf] using this

end Subgroup
end

-- ===== FiniteGroup/PrimaryPart.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-!
# Coset-counting lemmas in a finite group

Coset-counting lemmas used in the proof of the Herzog–Schönheim conjecture
for finite nilpotent groups (see `docs/erdos274/known-cases/BLUEPRINT.md`).

## Main results

* `Erdos274.card_inf_mul_card_map`: `|H ⊓ K| * |π_K(H)| = |H|` for the
  quotient map `π_K : G → G ⧸ K`, `K` normal.
* `Erdos274.smul_set_inter_smul_set_eq`: two intersecting cosets intersect in
  a coset of the intersection subgroup.
* `Erdos274.ncard_eq_sum_fiber_ncard`: counting a set fiberwise over `G ⧸ K`.
* `Erdos274.ncard_eq_card_mul_ncard_image`: a `P`-saturated set has
  `|P| · |image|` elements.
-/

section

namespace Erdos274

open scoped Pointwise

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
/-- For subgroups `H, K` with `K` normal, `|H ⊓ K| * |π_K(H)| = |H|`,
where `π_K : G → G ⧸ K` is the quotient map. -/
theorem card_inf_mul_card_map (H K : Subgroup G) [K.Normal] :
    Nat.card (H ⊓ K : Subgroup G) * Nat.card (H.map (QuotientGroup.mk' K)) =
      Nat.card H := by
  set f := (QuotientGroup.mk' K).comp H.subtype with hf
  have hker : f.ker = (H ⊓ K).subgroupOf H := by
    rw [hf, ← MonoidHom.comap_ker, QuotientGroup.ker_mk',
      Subgroup.inf_subgroupOf_left K H]
    rfl
  have hrange : f.range = H.map (QuotientGroup.mk' K) := by
    rw [hf, MonoidHom.range_comp, Subgroup.range_subtype]
  have h1 : Nat.card H =
      Nat.card (↥H ⧸ f.ker) * Nat.card f.ker :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hrange,
    hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv]
    at h1
  rw [mul_comm]
  exact h1.symm

omit [Finite G] in
/-- A coset containing `y` equals the `y`-translate of the subgroup. -/
lemma smul_set_eq_of_mem {a y : G} {L : Subgroup G}
    (hy : y ∈ a • (L : Set G)) : a • (L : Set G) = y • (L : Set G) :=
  (leftCoset_eq_iff L).mpr ((mem_leftCoset_iff a).mp hy)

omit [Finite G] in
/-- Cosets absorb right multiplication by subgroup elements. -/
lemma mul_mem_smul_coset {g y h : G} {H : Subgroup G}
    (hy : y ∈ g • (H : Set G)) (hh : h ∈ H) : y * h ∈ g • (H : Set G) := by
  rw [mem_leftCoset_iff] at hy ⊢
  simpa [mul_assoc] using H.mul_mem hy hh

omit [Finite G] in
/-- Two intersecting cosets intersect in a coset of the intersection. -/
theorem smul_set_inter_smul_set_eq {H K : Subgroup G} {g k x : G}
    (hx : x ∈ g • (H : Set G) ∩ k • (K : Set G)) :
    g • (H : Set G) ∩ k • (K : Set G) = x • ((H ⊓ K : Subgroup G) : Set G) := by
  obtain ⟨hxH, hxK⟩ := hx
  rw [smul_set_eq_of_mem hxH, smul_set_eq_of_mem hxK, ← Set.smul_set_inter,
    ← Subgroup.coe_inf]

omit [Finite G] in
/-- A left coset has the cardinality of the subgroup. -/
lemma ncard_smul_coset (x : G) (H : Subgroup G) :
    (x • (H : Set G)).ncard = Nat.card H := by
  rw [Set.ncard_smul_set, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe]

/-- Counting a set fiberwise over the quotient `G ⧸ K`. -/
lemma ncard_eq_sum_fiber_ncard (S : Set G) (K : Subgroup G) [Fintype (G ⧸ K)] :
    S.ncard = ∑ c : G ⧸ K, (S ∩ QuotientGroup.mk ⁻¹' {c}).ncard := by
  simpa [Set.preimage] using
    (ncard_eq_sum_set_fibers S (QuotientGroup.mk : G → G ⧸ K))

section CosetHelpers

omit [Finite G] in
/-- If `L ⊓ P = ⊥`, the quotient map `G → G ⧸ P` embeds `L`. -/
lemma card_map_mk'_of_inf_eq_bot {L P : Subgroup G} [P.Normal] (h : L ⊓ P = ⊥) :
    Nat.card (L.map (QuotientGroup.mk' P)) = Nat.card L := by
  have h1 := card_inf_mul_card_map L P
  rw [h] at h1
  simpa using h1

omit [Finite G] in
/-- If `P ⊓ Q = ⊥`, the quotient map `G → G ⧸ P` is injective on any coset
of `Q`. -/
lemma injOn_mk_smul_coset_of_inf_eq_bot {P Q : Subgroup G} (hPQ : P ⊓ Q = ⊥)
    (z : G) :
    Set.InjOn (QuotientGroup.mk : G → G ⧸ P) (z • (Q : Set G)) := by
  rintro u hu v hv huv
  obtain ⟨qu, hqu, rfl⟩ := hu
  obtain ⟨qv, hqv, rfl⟩ := hv
  have h1 : (z * qu)⁻¹ * (z * qv) ∈ P := (QuotientGroup.eq).mp huv
  have h2 : (z * qu)⁻¹ * (z * qv) ∈ Q := by
    have : (z * qu)⁻¹ * (z * qv) = qu⁻¹ * qv := by group
    rw [this]
    exact Q.mul_mem (Q.inv_mem hqu) hqv
  have h3 : (z * qu)⁻¹ * (z * qv) = 1 := by
    have := hPQ ▸ Subgroup.mem_inf.mpr ⟨h1, h2⟩
    simpa using this
  have h4 : qu = qv := by
    have h5 : (z * qu)⁻¹ * (z * qv) = qu⁻¹ * qv := by group
    rw [h5] at h3
    exact inv_mul_eq_one.mp h3
  simp [h4]

omit [Finite G] in
/-- The fiber of the quotient map over `mk z` is the coset `z • Q`. -/
lemma preimage_mk_singleton_eq (Q : Subgroup G) (z : G) :
    (QuotientGroup.mk ⁻¹' {(z : G ⧸ Q)} : Set G) = z • (Q : Set G) := by
  change {x : G | (x : G ⧸ Q) = (z : G ⧸ Q)} = z • (Q : Set G)
  exact QuotientGroup.eq_class_eq_leftCoset Q z

section
variable {G' : Type*} [Group G']

omit [Finite G] in
/-- A monoid hom maps a coset onto a coset of the image subgroup. -/
lemma image_smul_coset (f : G →* G') (x : G) (L : Subgroup G) :
    f '' (x • (L : Set G)) = f x • ((L.map f : Subgroup G') : Set G') := by
  rw [Set.image_smul_distrib, Subgroup.coe_map]

end

omit [Finite G] in
/-- A `Finset.biUnion` over the subtype of a finset equals the plain
`biUnion`. -/
lemma biUnion_subtype_univ {κ : Type*} (J : Finset κ)
    (f : κ → Finset ℕ) [Fintype J] :
    (Finset.univ : Finset J).biUnion (fun j ↦ f j) = J.biUnion f := by
  ext d
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Subtype.exists,
    exists_prop]

omit [Finite G] in
/-- The image in `G ⧸ K` of a coset of `L` has `|L.map (mk' K)|` elements. -/
lemma ncard_image_mk_smul_coset (K : Subgroup G) [K.Normal] (x : G)
    (L : Subgroup G) :
    ((QuotientGroup.mk '' (x • (L : Set G))) : Set (G ⧸ K)).ncard =
      Nat.card (L.map (QuotientGroup.mk' K)) := by
  rw [show (QuotientGroup.mk : G → G ⧸ K) = (QuotientGroup.mk' K : G →* G ⧸ K)
      from rfl,
    image_smul_coset (QuotientGroup.mk' K) x L, ncard_smul_coset]

omit [Finite G] in
/-- A set saturated for the quotient by `P` (closed under the `P`-fibers of
its elements) has cardinality `|P|` times the cardinality of its image:
it is the preimage of its image (`QuotientGroup.card_preimage_mk`). -/
lemma ncard_eq_card_mul_ncard_image {P : Subgroup G} {S : Set G}
    (hsat : ∀ x ∈ S, ∀ y : G,
      (QuotientGroup.mk y : G ⧸ P) = QuotientGroup.mk x → y ∈ S) :
    S.ncard = Nat.card P * (QuotientGroup.mk '' S : Set (G ⧸ P)).ncard := by
  have hS : QuotientGroup.mk ⁻¹' (QuotientGroup.mk '' S : Set (G ⧸ P)) = S :=
    (Set.subset_preimage_image _ S).antisymm' fun y ⟨x, hxS, hxy⟩ ↦ hsat x hxS y hxy.symm
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← QuotientGroup.card_preimage_mk, hS]

end CosetHelpers

end Erdos274
end

-- ===== FiniteGroup/MaximalNormal.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-!
# Maximal normal subgroups of finite groups

A nontrivial finite group has a maximal proper normal subgroup, and the
quotient by one is simple.  General group theory, used by the subnormal union
bound (`KnownCases.Subnormal.UnionBound`) and by the construction of a
prime-normal chain in a solvable group (`FiniteGroup.SolvablePrimeNormalChain`).
-/

section

namespace Erdos274

universe u

/-- A nontrivial finite group has a maximal proper normal subgroup. -/
lemma exists_maximal_normal (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    ∃ L : Subgroup G, L.Normal ∧ L ≠ ⊤ ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → L ≤ N → N = L := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  set S : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊤} with hS_def
  have hfin : S.Finite := Set.toFinite S
  have hne : S.Nonempty := ⟨⊥, Subgroup.normal_bot, bot_ne_top⟩
  obtain ⟨L, hLmem, hLmax⟩ := hfin.exists_maximal hne
  exact ⟨L, hLmem.1, hLmem.2,
    fun N hN hNtop hLN ↦ le_antisymm (hLmax ⟨hN, hNtop⟩ hLN) hLN⟩

/-- The quotient by a maximal proper normal subgroup is simple. -/
lemma isSimpleGroup_quotient_of_maximal_normal {G : Type u} [Group G]
    {L : Subgroup G} [L.Normal] (hne : L ≠ ⊤)
    (hmax : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → L ≤ N → N = L) :
    IsSimpleGroup (G ⧸ L) := by
  have hnontriv : Nontrivial (G ⧸ L) := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ L := by
      by_contra h
      push Not at h
      exact hne (Subgroup.eq_top_iff' L |>.mpr h)
    exact ⟨QuotientGroup.mk x, 1, by
      simpa [QuotientGroup.eq_one_iff] using hx⟩
  refine ⟨fun N hN ↦ ?_⟩
  set M : Subgroup G := N.comap (QuotientGroup.mk' L) with hM_def
  have hMnormal : M.Normal := hN.comap (QuotientGroup.mk' L)
  have hLM : L ≤ M := by
    intro x hx
    simp only [hM_def, Subgroup.mem_comap]
    have h1 : QuotientGroup.mk' L x = 1 := by
      simpa [QuotientGroup.eq_one_iff] using hx
    rw [h1]
    exact N.one_mem
  have hmap : M.map (QuotientGroup.mk' L) = N :=
    Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective L) N
  by_cases hMtop : M = ⊤
  · right
    rw [← hmap, hMtop]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective L)
  · left
    have hML : M = L := hmax M hMnormal hMtop hLM
    rw [← hmap, hML, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

end Erdos274
end

-- ===== FiniteGroup/SolvablePrimeNormalChain.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-! # Prime-normal chains in finite solvable groups -/

section

namespace Subgroup

universe u

/-- Auxiliary induction form with cardinality fuel. -/
private theorem primeNormalChain_top_of_isSolvable_aux :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n → Subgroup.PrimeNormalChain (⊤ : Subgroup G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ _ hn
    rcases subsingleton_or_nontrivial G with hs | hs
    · have htop : (⊤ : Subgroup G) = ⊥ := by
        ext x
        simp [Subsingleton.elim x 1]
      exact htop ▸ Subgroup.PrimeNormalChain.bot
    · obtain ⟨L, hLnormal, hLne, hLmax⟩ := Erdos274.exists_maximal_normal G
      have := hLnormal
      have hsimple : IsSimpleGroup (G ⧸ L) :=
        Erdos274.isSimpleGroup_quotient_of_maximal_normal hLne hLmax
      -- The simple quotient of a solvable group is commutative, hence of
      -- prime order.
      have hcomm : ∀ a b : G ⧸ L, a * b = b * a :=
        IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance
      let : CommGroup (G ⧸ L) :=
        { (inferInstance : Group (G ⧸ L)) with mul_comm := hcomm }
      have hprime : L.index.Prime := by
        rw [Subgroup.index_eq_card]
        exact IsSimpleGroup.prime_card
      -- Recurse into `L`.
      have hLlt : Nat.card L < n := by
        -- v4.33.1 port: `Subgroup.card_lt_of_lt` is not in this Mathlib.
        have h1 : 1 < L.index := Subgroup.one_lt_index_of_ne_top hLne
        have h2 := L.card_mul_index
        have h3 : 0 < Nat.card L := Nat.card_pos
        rw [← hn, ← h2]
        nlinarith
      have tail : Subgroup.PrimeNormalChain L :=
        (ih (Nat.card L) hLlt L rfl).map_subtype L
      exact Subgroup.PrimeNormalChain.step le_top (hLnormal.subgroupOf ⊤)
        (by rwa [Subgroup.relIndex_top_right]) tail

/-- **A finite solvable group has a prime-normal chain**: a composition
series from `⊥` to `⊤` whose successive quotients have prime order. -/
theorem PrimeNormalChain.of_isSolvable (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] : Subgroup.PrimeNormalChain (⊤ : Subgroup G) :=
  primeNormalChain_top_of_isSolvable_aux (Nat.card G) G rfl

end Subgroup
end

-- ===== KnownCases/Solvable/OrbitUnionBound.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-!
# Solvable HS: the orbit union bound (Lemma O)

`SOLVABLE_HS_TRACK.md` §9.5.  Let `G` act on a finite set `Ω`, let `H ≤ G`
carry a prime-normal chain, and let `Oᵢ` be orbits of subgroups `Kᵢ ≤ H`.
If every `|Oᵢ|` is coprime to the order of every point stabiliser in `H` along
`Oᵢ`, then

    Σ_{d ∣ some |Oᵢ|} φ(d) ≤ |⋃ Oᵢ|.

For `Ω = G ⧸ X` this is the orbit union bound on `X∖G` of the track; for the
regular action (`X = 1`) it is Sun 2004, Theorem 3.1 (`UnionBound.lean`).

**Coset convention.**  The track states Lemma O for *right* cosets `X∖G`, with
`K` acting by right multiplication, `Xy ↦ Xyk`.  Mathlib's `G ⧸ X` is the type
of *left* cosets `yX`, with `G` acting by left multiplication, `k • yX = kyX`.
Inversion `Xy ↦ y⁻¹X` is a bijection `X∖G ≃ G ⧸ X` carrying `Xyk` to
`k⁻¹ • y⁻¹X`.  Since `k ↦ k⁻¹` is a bijection of `K`, it maps each `K`-orbit on
`X∖G` onto a `K`-orbit on `G ⧸ X` of the same size.  It preserves unions, and
it carries point stabilisers `K ∩ y⁻¹Xy` to point stabilisers. So
`mass_le_ncard_iUnion_orbit_quotient` is exactly the track's statement.  The
general theorem `mass_le_ncard_iUnion_orbit` is stated for an arbitrary
`G`-set, so it is convention-free.

The proof inducts along the chain.  At a step `L ◁ H` of prime index `q`,
each orbit either stays a single `(Kᵢ ⊓ L)`-orbit or splits into `q` of them
(`card_orbit_inf_mul_relIndex`); splitting forces `q ∣ |Oᵢ|`, so by
coprimality it only happens where the stabilisers lie in `L`, and there the
`L`-orbits carry a `H ⧸ L`-valued label that the split pieces run through.
The divisor arithmetic is `mass_biUnion_le_sum_mass_fiber`.

No research axiom occurs in this file.
-/

section

namespace Erdos274

open MulAction Finset

universe u v w

variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]

section Helpers

/-- The stabiliser in a subgroup `K` is the stabiliser in `G` restricted to `K`. -/
lemma stabilizer_subgroup_eq (K : Subgroup G) (x : Ω) :
    stabilizer K x = (stabilizer G x).subgroupOf K := by
  ext k
  simp [mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.smul_def]

/-- Orbit–stabiliser for a subgroup, as a relative index. -/
lemma ncard_orbit_subgroup (K : Subgroup G) (x : Ω) :
    (orbit K x).ncard = (stabilizer G x).relIndex K := by
  rw [← index_stabilizer, stabilizer_subgroup_eq]
  rfl

/-- At a normal step `L ◁ H` of prime index `q`, a subgroup `A ≤ H` meets `L`
with relative index `1` or `q`. -/
lemma relIndex_eq_one_or_of_prime {H L A : Subgroup G} (hAH : A ≤ H)
    (hN : (L.subgroupOf H).Normal) (hq : (L.relIndex H).Prime) :
    L.relIndex A = 1 ∨ L.relIndex A = L.relIndex H := by
  have hdvd : L.relIndex A ∣ L.relIndex H := by
    rw [← Subgroup.relIndex_subgroupOf hAH]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  exact (Nat.dvd_prime hq).mp hdvd

/-- **Orbit splitting identity.**  For `K ≤ G`, `L ≤ G` and a point `x`:
`|O_{K ⊓ L}(x)| · [K : K ⊓ L] = [K_x : K_x ⊓ L] · |O_K(x)|`. -/
lemma card_orbit_inf_mul_relIndex (K L : Subgroup G) (x : Ω) :
    (orbit (K ⊓ L : Subgroup G) x).ncard * L.relIndex K =
      L.relIndex (stabilizer G x ⊓ K) * (orbit K x).ncard := by
  rw [ncard_orbit_subgroup, ncard_orbit_subgroup]
  have h1 := Subgroup.relIndex_inf_mul_relIndex (stabilizer G x) L K
  have h2 := Subgroup.relIndex_inf_mul_relIndex L (stabilizer G x) K
  rw [inf_comm L K, inf_comm (stabilizer G x) L] at *
  rw [h1, ← h2]

/-- A subgroup all of whose `y`-conjugates (`y ∈ H`) lie in `L ◁ H` lies in
`L`: transport of "`≤ L`" along conjugation inside `H`. -/
lemma le_of_conj_le {H L A : Subgroup G} (hLH : L ≤ H)
    (hN : (L.subgroupOf H).Normal) {y : G} (hy : y ∈ H)
    (h : ∀ s ∈ A, y * s * y⁻¹ ∈ L) : A ≤ L := by
  intro s hs
  have hys := h s hs
  have hmem : (⟨y * s * y⁻¹, hLH hys⟩ : H) ∈ L.subgroupOf H := hys
  have := hN.conj_mem _ hmem ⟨y⁻¹, H.inv_mem hy⟩
  simpa [Subgroup.mem_subgroupOf, mul_assoc] using this

end Helpers

section Label

/-! ### The `H ⧸ L` label

Fix `L ≤ H` with `L ◁ H`.  In each `H`-orbit choose a base point `b`; write
each point as `h • b` with `h ∈ H`.  Where `H_b ≤ L`, the coset `hL` is well
defined and `H`-equivariant; elsewhere the label is `1`. -/

variable (H : Subgroup G)

/-- A chosen base point of the `H`-orbit of `ω`. -/
noncomputable def orbitBase (ω : Ω) : Ω :=
  (Quotient.mk (orbitRel H Ω) ω).out

lemma orbitBase_mem (ω : Ω) : orbitBase H ω ∈ orbit H ω :=
  Quotient.mk_out (s := orbitRel H Ω) ω

lemma orbitBase_smul (x : H) (ω : Ω) : orbitBase H (x • ω) = orbitBase H ω := by
  unfold orbitBase
  congr 1
  exact Quotient.sound (mem_orbit ω x)

lemma exists_smul_orbitBase (ω : Ω) : ∃ h : H, h • orbitBase H ω = ω :=
  mem_orbit_symm.mp (orbitBase_mem H ω)

/-- The element of `H` carrying the base point to `ω`. -/
noncomputable def orbitLift (ω : Ω) : H := (exists_smul_orbitBase H ω).choose

lemma orbitLift_smul (ω : Ω) : orbitLift H ω • orbitBase H ω = ω :=
  (exists_smul_orbitBase H ω).choose_spec

variable (L : Subgroup G) [hN : (L.subgroupOf H).Normal]

open Classical in
/-- The label of a point in `H ⧸ L`. -/
noncomputable def orbitLabel (ω : Ω) : H ⧸ L.subgroupOf H :=
  if H ⊓ stabilizer G (orbitBase H ω) ≤ L then (orbitLift H ω : H ⧸ L.subgroupOf H)
  else 1

variable {H L}

/-- "`H_x ≤ L`" is the same at a point and at its base point. -/
lemma stab_le_iff_base (hLH : L ≤ H) (ω : Ω) :
    H ⊓ stabilizer G ω ≤ L ↔ H ⊓ stabilizer G (orbitBase H ω) ≤ L := by
  set b := orbitBase H ω
  set y := orbitLift H ω
  have hyb : (y : G) • b = ω := orbitLift_smul H ω
  constructor
  · intro h
    refine le_of_conj_le hLH hN y.2 fun s hs ↦ h (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · exact H.mul_mem (H.mul_mem y.2 (Subgroup.mem_inf.mp hs).1) (H.inv_mem y.2)
    · have hsb : s • b = b := mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hs).2
      rw [mem_stabilizer_iff, mul_smul, mul_smul, ← hyb, inv_smul_smul, hsb]
  · intro h
    refine le_of_conj_le hLH hN (H.inv_mem y.2) fun s hs ↦ h (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · exact H.mul_mem (H.mul_mem (H.inv_mem y.2) (Subgroup.mem_inf.mp hs).1)
        (H.inv_mem (H.inv_mem y.2))
    · have hsω : s • ω = ω := mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hs).2
      rw [mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, hyb, hsω]
      exact inv_smul_eq_iff.mpr hyb.symm

/-- Where stabilisers lie in `L`, the label is `H`-equivariant. -/
lemma orbitLabel_smul {ω : Ω} (hc : H ⊓ stabilizer G (orbitBase H ω) ≤ L) (x : H) :
    orbitLabel H L (x • ω) = (x : H ⧸ L.subgroupOf H) * orbitLabel H L ω := by
  have hb : orbitBase H (x • ω) = orbitBase H ω := orbitBase_smul H x ω
  have hc' : H ⊓ stabilizer G (orbitBase H (x • ω)) ≤ L := by rwa [hb]
  simp only [orbitLabel, hc, hc', ↓reduceIte]
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
  set b := orbitBase H ω
  set l' := orbitLift H (x • ω) with hl'
  set l := orbitLift H ω with hl
  have h1 : l' • b = x • ω := by
    have := orbitLift_smul H (x • ω)
    rwa [hb] at this
  have h2 : l • b = ω := orbitLift_smul H ω
  have hstab : (l'⁻¹ * (x * l)) • b = b := by
    rw [mul_smul, mul_smul, h2, ← h1, inv_smul_smul]
  have hmem : ((l'⁻¹ * (x * l) : H) : G) ∈ H ⊓ stabilizer G b :=
    Subgroup.mem_inf.mpr ⟨Subtype.property _,
      mem_stabilizer_iff.mpr (by simpa [Subgroup.smul_def] using hstab)⟩
  exact hc hmem

/-- The label is constant along `L`. -/
lemma orbitLabel_smul_of_mem (ω : Ω) (x : H) (hx : (x : G) ∈ L) :
    orbitLabel H L (x • ω) = orbitLabel H L ω := by
  by_cases hc : H ⊓ stabilizer G (orbitBase H ω) ≤ L
  · rw [orbitLabel_smul hc, (QuotientGroup.eq_one_iff x).mpr hx, one_mul]
  · have hc' : ¬ H ⊓ stabilizer G (orbitBase H (x • ω)) ≤ L := by
      rwa [orbitBase_smul]
    simp only [orbitLabel, hc, hc', ↓reduceIte]

end Label

section Step

/-! ### One step of the chain -/

variable {H L : Subgroup G} [hN : (L.subgroupOf H).Normal]

lemma relIndex_eq_of_not_le (hq : (L.relIndex H).Prime) {A : Subgroup G} (hAH : A ≤ H)
    (h : ¬ A ≤ L) : L.relIndex A = L.relIndex H :=
  (relIndex_eq_one_or_of_prime hAH hN hq).resolve_left
    fun h1 ↦ h (Subgroup.relIndex_eq_one.mp h1)

/-- "`K_x ≤ L`" is constant along a `K`-orbit. -/
lemma stab_inf_le_iff_smul (hLH : L ≤ H) {K : Subgroup G} (hKH : K ≤ H) (k : K) (ω : Ω) :
    stabilizer G ((k : G) • ω) ⊓ K ≤ L ↔ stabilizer G ω ⊓ K ≤ L := by
  constructor
  · intro h
    refine le_of_conj_le hLH hN (hKH k.2) fun s hs ↦ h (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · have hsω : s • ω = ω := mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hs).1
      rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, hsω]
    · exact K.mul_mem (K.mul_mem k.2 (Subgroup.mem_inf.mp hs).2) (K.inv_mem k.2)
  · intro h
    refine le_of_conj_le hLH hN (H.inv_mem (hKH k.2)) fun s hs ↦
      h (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · have hsω : s • ((k : G) • ω) = (k : G) • ω :=
        mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hs).1
      rw [mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, hsω, inv_smul_smul]
    · exact K.mul_mem (K.mul_mem (K.inv_mem k.2) (Subgroup.mem_inf.mp hs).2)
        (K.inv_mem (K.inv_mem k.2))

/-- The `(K ⊓ L)`-orbits inside one `K`-orbit all have the same size. -/
lemma ncard_orbit_inf_smul (hLH : L ≤ H) (hq : (L.relIndex H).Prime) {K : Subgroup G}
    (hKH : K ≤ H) (k : K) (ω : Ω) :
    (orbit (K ⊓ L : Subgroup G) ((k : G) • ω)).ncard =
      (orbit (K ⊓ L : Subgroup G) ω).ncard := by
  have e1 := card_orbit_inf_mul_relIndex K L ((k : G) • ω)
  have e2 := card_orbit_inf_mul_relIndex K L ω
  have hO : orbit K ((k : G) • ω) = orbit K ω := by
    rw [← Subgroup.smul_def]
    exact orbit_smul k ω
  have hr : L.relIndex (stabilizer G ((k : G) • ω) ⊓ K) =
      L.relIndex (stabilizer G ω ⊓ K) := by
    have key := stab_inf_le_iff_smul hLH hKH k ω
    by_cases hB : stabilizer G ω ⊓ K ≤ L
    · rw [Subgroup.relIndex_eq_one.mpr hB, Subgroup.relIndex_eq_one.mpr (key.mpr hB)]
    · rw [relIndex_eq_of_not_le hq (inf_le_right.trans hKH) hB,
        relIndex_eq_of_not_le hq (inf_le_right.trans hKH) fun h ↦ hB (key.mp h)]
  rw [hO, hr] at e1
  have hK0 : 0 < L.relIndex K := by
    rcases relIndex_eq_one_or_of_prime hKH hN hq with h | h <;> rw [h]
    · exact one_pos
    · exact hq.pos
  exact Nat.eq_of_mul_eq_mul_right hK0 (e1.trans e2.symm)

/-- Coprimality turns `q ∣ |O|` into `H_x ≤ L`. -/
lemma stab_le_of_dvd (hq : (L.relIndex H).Prime) (x : Ω) {n : ℕ}
    (hcop : Nat.Coprime n (Nat.card (H ⊓ stabilizer G x : Subgroup G)))
    (hdvd : L.relIndex H ∣ n) : H ⊓ stabilizer G x ≤ L := by
  by_contra h
  have h1 := relIndex_eq_of_not_le hq (inf_le_left : H ⊓ stabilizer G x ≤ H) h
  have h2 : L.relIndex H ∣ Nat.card (H ⊓ stabilizer G x : Subgroup G) :=
    h1 ▸ Subgroup.relIndex_dvd_card (H := L) (K := H ⊓ stabilizer G x)
  exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hdvd h2)

/-- **Same label, same piece.**  Two points of one `K`-orbit with the same label
lie in one `(K ⊓ L)`-orbit, provided `|O_K|` is coprime to `|H_x|`. -/
lemma mem_orbit_inf_of_label [Finite Ω] (hLH : L ≤ H) (hq : (L.relIndex H).Prime)
    {K : Subgroup G} (hKH : K ≤ H) {x y : Ω} (hy : y ∈ orbit K x)
    (hcop : Nat.Coprime (orbit K x).ncard (Nat.card (H ⊓ stabilizer G x : Subgroup G)))
    (hlab : orbitLabel H L y = orbitLabel H L x) : y ∈ orbit (K ⊓ L : Subgroup G) x := by
  obtain ⟨k, rfl⟩ := hy
  dsimp only at hlab ⊢
  by_cases hKL : K ≤ L
  · exact ⟨⟨k, Subgroup.mem_inf.mpr ⟨k.2, hKL k.2⟩⟩, by simp [Subgroup.smul_def]⟩
  have hrK := relIndex_eq_of_not_le hq hKH hKL
  have e := card_orbit_inf_mul_relIndex K L x
  by_cases hs : stabilizer G x ⊓ K ≤ L
  · rw [hrK, Subgroup.relIndex_eq_one.mpr hs, one_mul] at e
    have hc := stab_le_of_dvd hq x hcop (Dvd.intro_left _ e)
    have hcb := (stab_le_iff_base hLH x).mp hc
    have hk : (⟨k, hKH k.2⟩ : H) • x = k • x := by simp [Subgroup.smul_def]
    rw [← hk, orbitLabel_smul hcb] at hlab
    have h1 : ((⟨k, hKH k.2⟩ : H) : H ⧸ L.subgroupOf H) = 1 := mul_eq_right.mp hlab
    have hkL : (k : G) ∈ L :=
      (QuotientGroup.eq_one_iff (N := L.subgroupOf H) (⟨k, hKH k.2⟩ : H)).mp h1
    exact ⟨⟨k, Subgroup.mem_inf.mpr ⟨k.2, hkL⟩⟩, by simp [Subgroup.smul_def]⟩
  · rw [hrK, relIndex_eq_of_not_le hq (inf_le_right.trans hKH) hs] at e
    have hcard : (orbit (K ⊓ L : Subgroup G) x).ncard = (orbit K x).ncard :=
      Nat.eq_of_mul_eq_mul_right hq.pos (e.trans (mul_comm _ _))
    have hsub : orbit (K ⊓ L : Subgroup G) x ⊆ orbit K x := by
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨n, (Subgroup.mem_inf.mp n.2).1⟩, by simp [Subgroup.smul_def]⟩
    have heq : orbit (K ⊓ L : Subgroup G) x = orbit K x :=
      Set.eq_of_subset_of_ncard_le hsub hcard.ge (Set.toFinite _)
    rw [heq]
    exact mem_orbit x k

end Step

/-- Counting a finite set through the fibres of a labelling. -/
lemma ncard_eq_sum_ncard_label {γ : Type*} [Fintype γ] [Finite Ω]
    (S : Set Ω) (f : Ω → γ) : S.ncard = ∑ c : γ, (S ∩ {x | f x = c}).ncard := by
  exact ncard_eq_sum_set_fibers S f

/-- Base case of the orbit-union induction.  Kept separate so Lean does not
elaborate this branch under the dependent induction motive. -/
private theorem mass_le_ncard_iUnion_orbit_bot [Finite Ω] :
    ∀ (κ : Type w) [Fintype κ] (ω : κ → Ω) (K : κ → Subgroup G), (∀ i, K i ≤ ⊥) →
      (∀ i, ∀ x ∈ orbit (K i) (ω i), Nat.Coprime (orbit (K i) (ω i)).ncard
        (Nat.card (⊥ ⊓ stabilizer G x : Subgroup G))) →
      mass (univ.biUnion fun i ↦ ((orbit (K i) (ω i)).ncard).divisors) ≤
        (⋃ i, orbit (K i) (ω i)).ncard := by
  intro κ _ ω K hK _
  have hsing : ∀ i, orbit (K i) (ω i) = {ω i} := by
    intro i
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      have hk : (k : G) = 1 := Subgroup.mem_bot.mp (hK i k.2)
      simp [Subgroup.smul_def, hk]
    · rintro rfl
      exact mem_orbit_self _
  simp only [hsing, Set.ncard_singleton, Nat.divisors_one]
  rcases isEmpty_or_nonempty κ with hκ | hne
  · simp [mass]
  · obtain ⟨i⟩ := hne
    have : Nonempty κ := ⟨i⟩
    have hb : (univ.biUnion fun _ : κ ↦ ({1} : Finset ℕ)) = {1} := by
      ext d
      simp
    rw [hb]
    simp only [mass, Finset.sum_singleton, Nat.totient_one]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨ω i, Set.mem_iUnion.mpr ⟨i, rfl⟩⟩

/-- One prime-normal step of the orbit-union induction.  Factoring this out
keeps the large dependent proof term out of the `PrimeNormalChain` recursor. -/
private theorem mass_le_ncard_iUnion_orbit_step [Finite G] [Finite Ω]
    {H L : Subgroup G} (hLH : L ≤ H) [hN : (L.subgroupOf H).Normal]
    (hq : (L.relIndex H).Prime)
    (ih : ∀ (κ : Type w) [Fintype κ] (ω : κ → Ω) (K : κ → Subgroup G),
      (∀ i, K i ≤ L) →
      (∀ i, ∀ x ∈ orbit (K i) (ω i), Nat.Coprime (orbit (K i) (ω i)).ncard
        (Nat.card (L ⊓ stabilizer G x : Subgroup G))) →
      mass (univ.biUnion fun i ↦ ((orbit (K i) (ω i)).ncard).divisors) ≤
        (⋃ i, orbit (K i) (ω i)).ncard) :
    ∀ (κ : Type w) [Fintype κ] (ω : κ → Ω) (K : κ → Subgroup G), (∀ i, K i ≤ H) →
      (∀ i, ∀ x ∈ orbit (K i) (ω i), Nat.Coprime (orbit (K i) (ω i)).ncard
        (Nat.card (H ⊓ stabilizer G x : Subgroup G))) →
      mass (univ.biUnion fun i ↦ ((orbit (K i) (ω i)).ncard).divisors) ≤
        (⋃ i, orbit (K i) (ω i)).ncard := by
  intro κ _ ω K hK hcop
  classical
  set q := L.relIndex H
  have hqpos : 0 < q := hq.pos
  have : Fintype (H ⧸ L.subgroupOf H) := Fintype.ofFinite _
  have hγ : Fintype.card (H ⧸ L.subgroupOf H) = q := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  set W : κ → ℕ := fun i ↦ (orbit (K i) (ω i)).ncard
  set w : κ → ℕ := fun i ↦ (orbit (K i ⊓ L : Subgroup G) (ω i)).ncard
  have hw0 : ∀ i, w i ≠ 0 := fun i ↦
    ((Set.ncard_pos (Set.toFinite _)).mpr ⟨ω i, mem_orbit_self _⟩).ne'
  set cross : Finset κ :=
    univ.filter fun i ↦ ¬ K i ≤ L ∧ stabilizer G (ω i) ⊓ K i ≤ L
  have hcrossW : ∀ i ∈ cross, W i = q * w i := by
    intro i hi
    obtain ⟨hKL, hs⟩ := (Finset.mem_filter.mp hi).2
    have e := card_orbit_inf_mul_relIndex (K i) L (ω i)
    rw [relIndex_eq_of_not_le hq (hK i) hKL, Subgroup.relIndex_eq_one.mpr hs,
      one_mul] at e
    rw [mul_comm]
    exact e.symm
  have hlocalW : ∀ i ∉ cross, W i = w i := by
    intro i hi
    have e := card_orbit_inf_mul_relIndex (K i) L (ω i)
    by_cases hKL : K i ≤ L
    · rw [Subgroup.relIndex_eq_one.mpr hKL,
        Subgroup.relIndex_eq_one.mpr (inf_le_right.trans hKL), mul_one, one_mul] at e
      exact e.symm
    · have hs : ¬ stabilizer G (ω i) ⊓ K i ≤ L := fun hs ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKL, hs⟩)
      rw [relIndex_eq_of_not_le hq (hK i) hKL,
        relIndex_eq_of_not_le hq (inf_le_right.trans (hK i)) hs, mul_comm] at e
      exact (Nat.eq_of_mul_eq_mul_left hqpos e).symm
  set J : (H ⧸ L.subgroupOf H) → Finset κ := fun c ↦
    univ.filter fun i ↦ ∃ x ∈ orbit (K i) (ω i), orbitLabel H L x = c
  have hallJ : ∀ i, ∃ c, i ∈ J c := fun i ↦
    ⟨orbitLabel H L (ω i),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω i, mem_orbit_self _, rfl⟩⟩
  have hcrossJ : ∀ i ∈ cross, ∀ c, i ∈ J c := by
    intro i hi c
    obtain ⟨hKL, _⟩ := (Finset.mem_filter.mp hi).2
    have hdvd : q ∣ W i := ⟨w i, hcrossW i hi⟩
    have hc := stab_le_of_dvd hq (ω i) (hcop i (ω i) (mem_orbit_self _)) hdvd
    have hcb := (stab_le_iff_base hLH (ω i)).mp hc
    obtain ⟨k₀, hk₀K, hk₀L⟩ := SetLike.not_le_iff_exists.mp hKL
    have hg₀ : ((⟨k₀, hK i hk₀K⟩ : H) : H ⧸ L.subgroupOf H) ≠ 1 := fun h ↦
      hk₀L ((QuotientGroup.eq_one_iff (N := L.subgroupOf H)
        (⟨k₀, hK i hk₀K⟩ : H)).mp h)
    have : Fact q.Prime := ⟨hq⟩
    have hcard : Nat.card (H ⧸ L.subgroupOf H) = q := by
      rw [Nat.card_eq_fintype_card, hγ]
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_of_prime_card hcard hg₀ (g' := c * (orbitLabel H L (ω i))⁻¹))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((⟨k₀, hk₀K⟩ : K i) ^ m) • ω i, mem_orbit _ _, ?_⟩
    have hsm : ((⟨k₀, hk₀K⟩ : K i) ^ m) • ω i = ((⟨k₀, hK i hk₀K⟩ : H) ^ m) • ω i := by
      simp [Subgroup.smul_def]
    rw [hsm, orbitLabel_smul hcb, QuotientGroup.mk_zpow, hm, inv_mul_cancel_right]
  set U := ⋃ i, orbit (K i) (ω i) with hU
  have hfib : ∀ c, mass ((J c).biUnion fun i ↦ (w i).divisors) ≤
      (U ∩ {x | orbitLabel H L x = c}).ncard := by
    intro c
    rcases (J c).eq_empty_or_nonempty with hJc | _
    · simp [hJc, mass]
    have hx : ∀ i : J c, ∃ x ∈ orbit (K i) (ω i), orbitLabel H L x = c :=
      fun i ↦ (Finset.mem_filter.mp i.2).2
    choose x hxO hxl using hx
    have hOx : ∀ i : J c, orbit (K i) (x i) = orbit (K i) (ω i) := fun i ↦
      orbit_eq_iff.mpr (hxO i)
    have hPc : ∀ i : J c, (orbit (K i ⊓ L : Subgroup G) (x i)).ncard = w i := by
      intro i
      obtain ⟨k, hk⟩ := hxO i
      dsimp only at hk
      rw [← hk, Subgroup.smul_def]
      exact ncard_orbit_inf_smul hLH hq (hK i) k (ω i)
    have hsubO : ∀ i : J c, orbit (K i ⊓ L : Subgroup G) (x i) ⊆ orbit (K i) (ω i) := by
      intro i
      rw [← hOx i]
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨n, (Subgroup.mem_inf.mp n.2).1⟩, by simp [Subgroup.smul_def]⟩
    have hUc : U ∩ {x | orbitLabel H L x = c} =
        ⋃ i : J c, orbit (K i ⊓ L : Subgroup G) (x i) := by
      ext y
      simp only [hU, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨i, hyi⟩, hyl⟩
        have hiJ : i ∈ J c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyi, hyl⟩
        refine ⟨⟨i, hiJ⟩, ?_⟩
        have hy' : y ∈ orbit (K i) (x ⟨i, hiJ⟩) := (hOx ⟨i, hiJ⟩) ▸ hyi
        refine mem_orbit_inf_of_label hLH hq (hK i) hy' ?_ ?_
        · rw [hOx ⟨i, hiJ⟩]
          exact hcop i _ (hxO ⟨i, hiJ⟩)
        · rw [hyl, hxl]
      · rintro ⟨i, hyi⟩
        refine ⟨⟨i, hsubO i hyi⟩, ?_⟩
        obtain ⟨n, rfl⟩ := hyi
        dsimp only
        have hn : n • x i = (⟨n, hK i (Subgroup.mem_inf.mp n.2).1⟩ : H) • x i := by
          simp [Subgroup.smul_def]
        rw [hn, orbitLabel_smul_of_mem (H := H) (L := L) (x i)
          ⟨n, hK i (Subgroup.mem_inf.mp n.2).1⟩ (Subgroup.mem_inf.mp n.2).2, hxl]
    have hIH := ih (J c) (fun i ↦ x i) (fun i ↦ K i ⊓ L) (fun _ ↦ inf_le_right) (by
      intro i z hz
      rw [hPc i]
      have hwW : w i ∣ W i := by
        by_cases hi : (i : κ) ∈ cross
        · exact ⟨q, by rw [hcrossW i hi, mul_comm]⟩
        · rw [hlocalW i hi]
      have hdc : Nat.card (L ⊓ stabilizer G z : Subgroup G) ∣
          Nat.card (H ⊓ stabilizer G z : Subgroup G) :=
        Subgroup.card_dvd_of_le (inf_le_inf_right _ hLH)
      exact Nat.Coprime.coprime_dvd_right hdc
        (Nat.Coprime.coprime_dvd_left hwW (hcop i z (hsubO i hz))))
    have hmass : ((J c).biUnion fun i ↦ (w i).divisors) =
        univ.biUnion (fun i : J c ↦
          ((orbit (K i ⊓ L : Subgroup G) (x i)).ncard).divisors) := by
      rw [← biUnion_subtype_univ (J c) (fun i ↦ (w i).divisors)]
      exact Finset.biUnion_congr rfl fun i _ ↦ by rw [hPc i]
    rw [hmass, hUc]
    exact hIH
  calc mass (univ.biUnion fun i ↦ ((orbit (K i) (ω i)).ncard).divisors)
      = mass (univ.biUnion fun i ↦ (W i).divisors) := rfl
    _ ≤ ∑ c, mass ((J c).biUnion fun i ↦ (w i).divisors) :=
        mass_biUnion_le_sum_mass_fiber hq.ne_zero hγ w W hw0 J cross hcrossW hlocalW
          hcrossJ hallJ
    _ ≤ ∑ c, (U ∩ {x | orbitLabel H L x = c}).ncard :=
        Finset.sum_le_sum fun c _ ↦ hfib c
    _ = U.ncard := (ncard_eq_sum_ncard_label U _).symm

/-- **Lemma O (orbit union bound)**, along a prime-normal chain.  If `G` acts on
the finite set `Ω`, `Kᵢ ≤ H`, and each `|Oᵢ| = |Kᵢ • ωᵢ|` is coprime to
`|H ⊓ G_x|` for every `x ∈ Oᵢ`, then the divisor mass of the `|Oᵢ|` is at most
`|⋃ Oᵢ|`. -/
theorem mass_le_ncard_iUnion_orbit [Finite G] [Finite Ω] {H : Subgroup G}
    (c : Subgroup.PrimeNormalChain H) :
    ∀ (κ : Type w) [Fintype κ] (ω : κ → Ω) (K : κ → Subgroup G), (∀ i, K i ≤ H) →
      (∀ i, ∀ x ∈ orbit (K i) (ω i), Nat.Coprime (orbit (K i) (ω i)).ncard
        (Nat.card (H ⊓ stabilizer G x : Subgroup G))) →
      mass (univ.biUnion fun i ↦ ((orbit (K i) (ω i)).ncard).divisors) ≤
        (⋃ i, orbit (K i) (ω i)).ncard := by
  induction c with
  | bot => exact mass_le_ncard_iUnion_orbit_bot
  | @step H L hLH hN hq tail ih =>
      exact mass_le_ncard_iUnion_orbit_step hLH hq ih

/-- In `G ⧸ X` every point stabiliser has the order of `X`. -/
lemma card_stabilizer_quotient [Finite G] (X : Subgroup G) (x : G ⧸ X) :
    Nat.card (stabilizer G x) = Nat.card X := by
  have h1 : (stabilizer G x).index = X.index := index_stabilizer_of_transitive G x
  have h2 := (stabilizer G x).card_mul_index
  have h3 := X.card_mul_index
  rw [h1, ← h3] at h2
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero X.index_ne_zero_of_finite) h2

/-- **Lemma O, solvable form** (`SOLVABLE_HS_TRACK.md` §9.5).  In a finite
solvable group `G`, orbits `Oᵢ` of subgroups `Kᵢ` on `G ⧸ X` whose sizes are
coprime to `|X|` satisfy `Σ_{d ∣ some |Oᵢ|} φ(d) ≤ |⋃ Oᵢ|`.  With `X = 1` this is
BFF's Lemma IV for solvable groups (Sun 2004, Thm 3.1).  Mathlib's `G ⧸ X` is
left cosets; the track's right-coset form `X∖G` follows by inversion (see the
module docstring). -/
theorem mass_le_ncard_iUnion_orbit_quotient [Finite G] [Group.IsSolvable G]
    (X : Subgroup G) {κ : Type w} [Fintype κ] (ω : κ → G ⧸ X) (K : κ → Subgroup G)
    (hcop : ∀ i, Nat.Coprime (orbit (K i) (ω i)).ncard (Nat.card X)) :
    mass (univ.biUnion fun i ↦ ((orbit (K i) (ω i)).ncard).divisors) ≤
      (⋃ i, orbit (K i) (ω i)).ncard :=
  mass_le_ncard_iUnion_orbit (Subgroup.PrimeNormalChain.of_isSolvable G) κ ω K
    (fun _ ↦ le_top) fun i x _ ↦ by
      rw [top_inf_eq, card_stabilizer_quotient]
      exact hcop i

end Erdos274
end

-- ===== KnownCases/Solvable/QuotientShadow/Basic.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-! # Basic quotient-shadow geometry and divisor mass -/

section

namespace Erdos274

open MulAction Finset
open scoped Pointwise

universe u v

namespace QuotientShadow

variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open NormaliserSlice MassForm

section Shadow

variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)
/-- The shadow of part `j`: the left `F`-cosets its cell meets. -/
def shadow (j : ι) : Set (G ⧸ F) := {δ | (piece C F j δ).Nonempty}

/-- `sⱼ = [Hⱼ F : F]`: the number of `F`-cosets met by part `j`. -/
noncomputable def sz (j : ι) : ℕ := (shadow C F j).ncard

lemma card_eq_mul_sz (j : ι) :
    Nat.card (C.parts j) = Nat.card (C.parts j ⊓ F : Subgroup G) * sz C F j :=
  card_eq_mul_ncard_hits C F j

lemma sz_pos (j : ι) : 0 < sz C F j := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  have := card_eq_mul_sz C F j
  rw [h, mul_zero] at this
  exact Nat.card_pos.ne' this

lemma mem_shadow_iff {j : ι} {δ : G ⧸ F} :
    δ ∈ shadow C F j ↔ ∃ h ∈ C.parts j, ((C.reps j * h : G) : G ⧸ F) = δ := by
  change (piece C F j δ).Nonempty ↔ _
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hc, hδ⟩ := (mem_piece C F).mp hx
    rw [mem_leftCoset_iff] at hc
    exact ⟨_, hc, by simpa using hδ⟩
  · rintro ⟨h, hh, hδ⟩
    refine ⟨C.reps j * h, (mem_piece C F).mpr ⟨?_, hδ⟩⟩
    rw [mem_leftCoset_iff]
    simpa using hh


end Shadow
end QuotientShadow

namespace SevenJoin

variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
variable (C : Group.ExactCovering G κ) (F : Subgroup G)

/-- If every part meeting `Ω` belongs to `T`, its preimage is covered by the
cells of `T`. -/
theorem card_mul_ncard_le_of_meet (Ω : Set (G ⧸ F)) (T : Finset κ)
    (hT : ∀ j, ∀ δ ∈ Ω, δ ∈ QuotientShadow.shadow C F j → j ∈ T) :
    Nat.card F * Ω.ncard ≤ ∑ j ∈ T, Nat.card (C.parts j) := by
  classical
  rw [← QuotientShadow.card_ptsOf]
  have hsub : (QuotientGroup.mk ⁻¹' Ω : Set G) ⊆
      (QuotientShadow.ptsOf C T : Set G) := by
    intro z hz
    obtain ⟨k, hk⟩ := C.exists_mem z
    have hks : (z : G ⧸ F) ∈ QuotientShadow.shadow C F k := by
      rw [QuotientShadow.mem_shadow_iff]
      exact ⟨(C.reps k)⁻¹ * z, (mem_leftCoset_iff _).mp hk, by simp⟩
    rw [Finset.mem_coe]
    exact Finset.mem_biUnion.mpr ⟨k, hT k _ hz hks,
      (MassForm.mem_cell C).mpr hk⟩
  have h1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at h1
  have h2 := QuotientGroup.card_preimage_mk F Ω
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h2
  rw [← h2]
  exact h1

/-- Sharing an `F`-coset with a non-universal part forces non-universality. -/
theorem not_le_of_meet {j k : κ} (hj : ¬ F ≤ C.parts j) {δ : G ⧸ F}
    (hδj : δ ∈ QuotientShadow.shadow C F j)
    (hδk : δ ∈ QuotientShadow.shadow C F k) : ¬ F ≤ C.parts k := by
  intro hle
  obtain ⟨h, hh, hδ⟩ := (QuotientShadow.mem_shadow_iff C F).mp hδj
  obtain ⟨h', hh', hδ'⟩ := (QuotientShadow.mem_shadow_iff C F).mp hδk
  have hq : (C.reps k * h')⁻¹ * (C.reps j * h) ∈ F :=
    QuotientGroup.eq.mp (hδ'.trans hδ.symm)
  have hx : C.reps j * h ∈ C.reps k • (C.parts k : Set G) := by
    have := NormaliserSlice.mul_mem_cell C
      (show C.reps k * h' ∈ C.reps k • (C.parts k : Set G) from
        Set.smul_mem_smul_set hh') (hle hq)
    have e : C.reps k * h' * ((C.reps k * h')⁻¹ * (C.reps j * h)) =
        C.reps j * h := by group
    rwa [e] at this
  have hjc : C.reps j * h ∈ C.reps j • (C.parts j : Set G) :=
    Set.smul_mem_smul_set hh
  have hjk := NormaliserSlice.eq_of_mem_cell C hjc hx
  exact hj (by rw [hjk]; exact hle)

end SevenJoin

namespace QuotientShadow

variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]

section Shadow

variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)

open Classical in
/-- The non-universal parts: `F ≰ Hⱼ`. -/
noncomputable def nonUniv : Finset ι := univ.filter fun j ↦ ¬ F ≤ C.parts j

/-- `F`-cosets met by non-universal parts contain only non-universal points. -/
lemma card_mul_ncard_le (W : Finset ι) (hW : ∀ j ∈ W, ¬ F ≤ C.parts j)
    (Ω : Set (G ⧸ F)) (hΩ : ∀ δ ∈ Ω, ∃ j ∈ W, δ ∈ shadow C F j) :
    Nat.card F * Ω.ncard ≤ ∑ j ∈ nonUniv C F, Nat.card (C.parts j) := by
  classical
  apply SevenJoin.card_mul_ncard_le_of_meet C F Ω (nonUniv C F)
  intro k δ hδ hδk
  obtain ⟨j, hjW, hδj⟩ := hΩ δ hδ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    SevenJoin.not_le_of_meet C F (hW j hjW) hδj hδk⟩

variable [F.Normal]

/-- The shadow of part `j` is an orbit of a subgroup of `G/F` (left regular
action): the orbit of `gⱼF` under `ḡⱼ H̄ⱼ ḡⱼ⁻¹`. -/
def shK (j : ι) : Subgroup (G ⧸ F) :=
  (C.parts j).map ((MulAut.conj ((C.reps j : G) : G ⧸ F)).toMonoidHom.comp
    (QuotientGroup.mk' F))

lemma orbit_shK (j : ι) :
    orbit (shK C F j) ((C.reps j : G) : G ⧸ F) = shadow C F j := by
  ext δ
  rw [MulAction.mem_orbit_iff, mem_shadow_iff]
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hk
    refine ⟨h, hh, ?_⟩
    rw [Subgroup.mk_smul, smul_eq_mul]
    simp [MulAut.conj_apply]
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨_, (show _ ∈ shK C F j from Subgroup.mem_map.mpr ⟨h, hh, rfl⟩)⟩, ?_⟩
    rw [Subgroup.mk_smul, smul_eq_mul]
    simp [MulAut.conj_apply]

lemma sz_dvd_index (j : ι) : sz C F j ∣ F.index := by
  rw [sz, ← orbit_shK, ← index_stabilizer]
  exact (Subgroup.index_dvd_card _).trans (Subgroup.card_subgroup_dvd_card _)

/-- Lemma O with `X = 1` on `G/F`, applied to shadows. -/
lemma divisorMass_le_ncard_shadows [Group.IsSolvable G] (W : Finset ι) :
    divisorMass (W.image (sz C F)) ≤ (⋃ j ∈ W, shadow C F j).ncard := by
  classical
  let κ := {j // j ∈ W}
  let K : κ → Subgroup (G ⧸ F) := fun i ↦ shK C F i.1
  let ω : κ → G ⧸ F := fun i ↦ ((C.reps i.1 : G) : G ⧸ F)
  have hO := mass_le_ncard_iUnion_orbit (H := (⊤ : Subgroup (G ⧸ F)))
    (Subgroup.PrimeNormalChain.of_isSolvable (G ⧸ F)) κ ω K (fun _ ↦ le_top)
    (fun i x _ ↦ by
      have hst : stabilizer (G ⧸ F) x = ⊥ := by
        ext k
        simp
      rw [top_inf_eq, hst, Subgroup.card_bot]
      exact Nat.coprime_one_right _)
  have hD : divisorClosure (W.image (sz C F)) ⊆
      univ.biUnion fun i : κ ↦ ((orbit (K i) (ω i)).ncard).divisors := by
    intro d hd
    obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, ?_⟩
    change d ∈ ((orbit (shK C F j) ((C.reps j : G) : G ⧸ F)).ncard).divisors
    rw [orbit_shK]
    exact hdt
  have hU : (⋃ i, orbit (K i) (ω i)) ⊆ ⋃ j ∈ W, shadow C F j := by
    intro δ hδ
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hδ
    change δ ∈ orbit (shK C F i.1) ((C.reps i.1 : G) : G ⧸ F) at hi
    rw [orbit_shK] at hi
    exact Set.mem_iUnion₂.mpr ⟨i.1, i.2, hi⟩
  exact (mass_mono hD).trans (hO.trans (Set.ncard_le_ncard hU))

end Shadow

end QuotientShadow

end Erdos274
end

-- ===== KnownCases/Solvable/ExpWeight.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-!
# The untruncated product-geometric weight on `ι → ℕ`

`DECISION_LOG` D98 §§13–14.  The `p = 7` closure of step 4 compares index
sums `∑ 1/d` with the reciprocal mass of translated up-sets.  It needs the
translation identity `W(S + e) = w(e)·W(S)` **with equality**: it subtracts
`W(U + 3e₂ + e₇)`, so the one-sided box bound of `BoxShift.sum_weight_shiftUp_le`
is not enough.  Equality holds without truncation, so this file works on all
of `ι → ℕ`, with values in `ℝ≥0∞`, where every sum exists.

For ratios `r : ι → ℝ≥0∞`,

    w(z) = ∏ᵢ rᵢ^{zᵢ},        W(S) = ∑_{z ∈ S} w(z).

With `rᵢ = 1/qᵢ`, `w(v(d)) = 1/d`, so `W` is the reciprocal mass of the
exact-covering language.

* `W_mono`, `W_union_add_inter`, `W_union_of_disjoint`, `W_singleton`,
  `W_finset`: `W` is a measure on the discrete space, in the form needed.
* `W_shift`: `W(S + e) = w(e)·W(S)`, exactly.
* `W_pi`: the mass of a product set is the product of the coordinate
  masses (`tsum_pi`).
* `W_univ`: `W(ℕ^ι) = ∏ᵢ (1 − rᵢ)⁻¹`, the Mertens product `Π` when
  `rᵢ = 1/qᵢ`.  This is where `Π` comes from; it is not an input.

This file imports only `Mathlib.*`.
-/

section

namespace Erdos274

namespace ExpWeight

open scoped ENNReal
open Set

variable {ι : Type*} [Fintype ι]

/-- The product-geometric weight `w(z) = ∏ᵢ rᵢ^{zᵢ}`. -/
noncomputable def w (r : ι → ℝ≥0∞) (z : ι → ℕ) : ℝ≥0∞ := ∏ i, r i ^ z i

/-- The untruncated mass `W(S) = ∑_{z ∈ S} w(z)`. -/
noncomputable def W (r : ι → ℝ≥0∞) (S : Set (ι → ℕ)) : ℝ≥0∞ :=
  ∑' z, S.indicator (w r) z

/-- The translate `S + e`. -/
def shift (e : ι → ℕ) (S : Set (ι → ℕ)) : Set (ι → ℕ) := (· + e) '' S

variable {r : ι → ℝ≥0∞}

theorem w_add (r : ι → ℝ≥0∞) (a b : ι → ℕ) : w r (a + b) = w r a * w r b := by
  simp only [w, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

omit [Fintype ι] in
theorem mem_shift {e : ι → ℕ} {S : Set (ι → ℕ)} {z : ι → ℕ} :
    z ∈ shift e S ↔ e ≤ z ∧ z - e ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i ↦ Nat.le_add_left _ _, ?_⟩
    have : y + e - e = y := funext fun i ↦ Nat.add_sub_cancel (y i) (e i)
    rwa [this]
  · rintro ⟨hez, hz⟩
    exact ⟨z - e, hz, funext fun i ↦ Nat.sub_add_cancel (hez i)⟩

omit [Fintype ι] in
theorem add_mem_shift {e : ι → ℕ} {S : Set (ι → ℕ)} {y : ι → ℕ} (hy : y ∈ S) :
    y + e ∈ shift e S :=
  ⟨y, hy, rfl⟩

/-! ### `W` is a measure on the discrete space -/

theorem W_mono {S T : Set (ι → ℕ)} (h : S ⊆ T) : W r S ≤ W r T :=
  ENNReal.tsum_le_tsum fun z ↦ indicator_le_indicator_of_subset h (fun _ ↦ zero_le) z

/-- Inclusion–exclusion for two sets, in the additive form `ℝ≥0∞` wants. -/
theorem W_union_add_inter (S T : Set (ι → ℕ)) :
    W r (S ∪ T) + W r (S ∩ T) = W r S + W r T := by
  simp only [W, ← ENNReal.tsum_add]
  exact tsum_congr fun z ↦ indicator_union_add_inter_apply (w r) S T z

@[simp] theorem W_empty : W r ∅ = 0 := by simp [W]

theorem W_union_of_disjoint {S T : Set (ι → ℕ)} (h : Disjoint S T) :
    W r (S ∪ T) = W r S + W r T := by
  have := W_union_add_inter (r := r) S T
  rwa [h.inter_eq, W_empty, add_zero] at this

theorem W_union_le (S T : Set (ι → ℕ)) : W r (S ∪ T) ≤ W r S + W r T := by
  rw [← W_union_add_inter]
  exact le_self_add

theorem W_singleton (z : ι → ℕ) : W r {z} = w r z := by
  rw [W, tsum_eq_single z fun y hy ↦ indicator_of_notMem (by simpa using hy) _]
  exact indicator_of_mem rfl _

theorem W_finset (s : Finset (ι → ℕ)) : W r (s : Set (ι → ℕ)) = ∑ z ∈ s, w r z := by
  exact (sum_eq_tsum_indicator (w r) s).symm

/-! ### Translation is exact -/

/-- **`W(S + e) = w(e)·W(S)`.**  Translation by `e` is injective and multiplies
every weight by `w(e)`; there is no boundary to lose mass at. -/
theorem W_shift (e : ι → ℕ) (S : Set (ι → ℕ)) : W r (shift e S) = w r e * W r S := by
  have hinj : Function.Injective (· + e : (ι → ℕ) → ι → ℕ) := add_left_injective e
  have hsupp : Function.support ((shift e S).indicator (w r)) ⊆ range (· + e) :=
    (support_indicator_subset).trans (image_subset_range _ _)
  rw [W, ← hinj.tsum_eq hsupp, W, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  by_cases hy : y ∈ S
  · rw [indicator_of_mem (add_mem_shift hy), indicator_of_mem hy, w_add, mul_comm]
  · rw [indicator_of_notMem, indicator_of_notMem hy, mul_zero]
    rintro ⟨y', hy', h⟩
    exact hy (hinj h ▸ hy')

/-- A single translate: `W(y + ℕⁿ) = w(y)·W(ℕⁿ)`, the mass of the principal
up-set of `y`. -/
theorem W_Ici (y : ι → ℕ) : W r (Ici y) = w r y * W r univ := by
  rw [← W_shift]
  congr 1
  ext z
  simp [mem_shift]

/-! ### Product sets, and the total mass -/

theorem tsum_pi_fin : ∀ (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞),
    ∑' z : Fin n → ℕ, ∏ i, f i (z i) = ∏ i, ∑' m, f i m
  | 0, f => by
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ) fun b hb ↦ (hb (Subsingleton.elim _ _)).elim]
    simp
  | n + 1, f => by
    rw [← (Fin.consEquiv fun _ ↦ ℕ).tsum_eq (fun z ↦ ∏ i, f i (z i)), ENNReal.tsum_prod']
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_pi_fin n (fun i ↦ f i.succ)]

/-- A sum of products over `ι → ℕ` is the product of the coordinate sums. -/
theorem tsum_pi (f : ι → ℕ → ℝ≥0∞) : ∑' z : ι → ℕ, ∏ i, f i (z i) = ∏ i, ∑' m, f i m := by
  let e := Fintype.equivFin ι
  rw [← (e.arrowCongr (Equiv.refl ℕ)).symm.tsum_eq]
  have h1 : ∀ y : Fin (Fintype.card ι) → ℕ,
      ∏ i, f i ((e.arrowCongr (Equiv.refl ℕ)).symm y i) = ∏ k, f (e.symm k) (y k) := fun y ↦
    Fintype.prod_equiv e _ _ fun i ↦ by simp [Equiv.arrowCongr]
  simp only [h1]
  rw [tsum_pi_fin]
  exact (Fintype.prod_equiv e _ _ fun i ↦ by simp).symm

/-- **The mass of a product set** is the product of the coordinate masses. -/
theorem W_pi (C : ι → Set ℕ) :
    W r (univ.pi C) = ∏ i, ∑' m, (C i).indicator (r i ^ ·) m := by
  rw [W, ← tsum_pi]
  refine tsum_congr fun z ↦ ?_
  by_cases hz : z ∈ univ.pi C
  · rw [indicator_of_mem hz, w]
    exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hz i (mem_univ i)) _).symm
  · rw [indicator_of_notMem hz]
    obtain ⟨i, hi⟩ : ∃ i, z i ∉ C i := by simpa [Set.mem_univ_pi] using hz
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

/-- **`W(ℕ^ι) = ∏ᵢ (1 − rᵢ)⁻¹`.**  With `rᵢ = 1/qᵢ` this is `∏ qᵢ/(qᵢ − 1)`. -/
theorem W_univ (r : ι → ℝ≥0∞) : W r univ = ∏ i, (1 - r i)⁻¹ := by
  rw [← Set.pi_univ, W_pi]
  simp [ENNReal.tsum_geometric]

/-! ### Generic weight bookkeeping -/

variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}

theorem W_biUnion_le {α : Type*} (r : ι → ℝ≥0∞) (s : Finset α)
    (S : α → Set (ι → ℕ)) :
    W r (⋃ x ∈ s, S x) ≤ ∑ x ∈ s, W r (S x) := by
  simpa only [W, ← tsum_subtype] using ENNReal.tsum_biUnion_le (w r) s S

theorem sum_le_W_of_mapsTo (J : Finset κ) (g : κ → ι → ℕ)
    (hinj : Set.InjOn g J) {S : Set (ι → ℕ)} (hS : ∀ p ∈ J, g p ∈ S) :
    ∑ p ∈ J, w r (g p) ≤ W r S := by
  classical
  rw [← Finset.sum_image hinj, ← W_finset]
  refine W_mono fun z hz ↦ ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
  exact hS p hp

/-- The weights of distinct points in a finite family, together with one new
point, are bounded by the weight of any set containing them. -/
theorem sum_add_weight_le_W_of_injOn {κ : Type*}
    (J : Finset κ) (f : κ → ι → ℕ) (hinj : Set.InjOn f J)
    (x : ι → ℕ) (S : Set (ι → ℕ)) (hx : x ∈ S)
    (hxnot : ∀ j ∈ J, x ≠ f j) (hS : ∀ j ∈ J, f j ∈ S) :
    (∑ j ∈ J, w r (f j)) + w r x ≤ W r S := by
  classical
  let T := J.image f
  have hxT : x ∉ T := by
    intro h
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
    exact hxnot j hj heq.symm
  calc (∑ j ∈ J, w r (f j)) + w r x
      = W r ((insert x T : Finset (ι → ℕ)) : Set (ι → ℕ)) := by
          rw [W_finset, Finset.sum_insert hxT, Finset.sum_image hinj]
          simp [add_comm]
    _ ≤ W r S := W_mono fun z hz ↦ by
          rw [Finset.coe_insert] at hz
          rcases hz with rfl | hz
          · exact hx
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
            exact hS j hj

theorem W_image_add (s : Finset (ι → ℕ)) (e : ι → ℕ) :
    W r ((s.image (· + e) : Finset (ι → ℕ)) : Set (ι → ℕ)) =
      w r e * ∑ h ∈ s, w r h := by
  rw [W_finset, Finset.sum_image (fun x _ y _ hxy ↦ add_right_cancel hxy), Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [w_add, mul_comm]

theorem w_ne_top (hr : ∀ k, r k ≠ ⊤) (z : ι → ℕ) : w r z ≠ ⊤ :=
  ENNReal.prod_ne_top fun k _ ↦ ENNReal.pow_ne_top (hr k)

theorem w_ne_zero (hr0 : ∀ k, r k ≠ 0) (z : ι → ℕ) : w r z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ ↦ pow_ne_zero _ (hr0 k)

theorem one_le_W_univ : 1 ≤ W r univ := by
  have hzero : w r 0 = 1 := by simp [w]
  rw [← hzero, ← W_singleton]
  exact W_mono (subset_univ _)

end ExpWeight

/-! ### Compatibility wrappers for the original SevenClosure names -/

namespace SevenClosure

open Set ExpWeight
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}

theorem W_biUnion_le {α : Type*} (r : ι → ℝ≥0∞) (s : Finset α)
    (S : α → Set (ι → ℕ)) :
    W r (⋃ x ∈ s, S x) ≤ ∑ x ∈ s, W r (S x) := ExpWeight.W_biUnion_le r s S

theorem sum_le_W_of_mapsTo (J : Finset κ) (g : κ → ι → ℕ)
    (hinj : Set.InjOn g J) {S : Set (ι → ℕ)} (hS : ∀ p ∈ J, g p ∈ S) :
    ∑ p ∈ J, w r (g p) ≤ W r S := ExpWeight.sum_le_W_of_mapsTo J g hinj hS

theorem W_image_add (s : Finset (ι → ℕ)) (e : ι → ℕ) :
    W r ((s.image (· + e) : Finset (ι → ℕ)) : Set (ι → ℕ)) =
      w r e * ∑ h ∈ s, w r h := ExpWeight.W_image_add s e

theorem w_ne_top (hr : ∀ k, r k ≠ ⊤) (z : ι → ℕ) : w r z ≠ ⊤ := ExpWeight.w_ne_top hr z

theorem w_ne_zero (hr0 : ∀ k, r k ≠ 0) (z : ι → ℕ) : w r z ≠ 0 := ExpWeight.w_ne_zero hr0 z

theorem one_le_W_univ : 1 ≤ W r univ := ExpWeight.one_le_W_univ
end SevenClosure

end Erdos274
end

-- ===== KnownCases/Solvable/ApexCharging.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-!
# Apexes, the 2/7 defect, and the charging lemma

`DECISION_LOG` D98 §§13–14.  Fix two coordinates `i ≠ j` and a shift length
`t ≥ 1`, and put `eᵢ = t·δᵢ`, `eⱼ = δⱼ`.  (At `p = 7`: `i` is the prime `2`,
`t = ord₇ 2 = 3`, and `j` is the prime `7`.)  Let `H₀` be an antichain (the
minimal heads) and `U = up H₀`.

* `defect U eᵢ eⱼ = ((U + eᵢ) ∩ (U + eⱼ)) ∖ (U + eᵢ + eⱼ)` is Sol's set `𝒟`.
  `W_shift_union_add_defect` is the exact inclusion–exclusion
  `W((U+eᵢ) ∪ (U+eⱼ)) + W(𝒟) + w(eᵢ)w(eⱼ)W(U) = (w(eᵢ) + w(eⱼ))W(U)`.
* The **apexes** of a minimal head `h` are `h + eⱼ` (the exact-7 point) and
  `h + eᵢ` (the exact-8 point).  `apex_notMem_shift_add` shows that neither
  lies in `U + eᵢ + eⱼ`.  Consequently an apex lies in `𝒟` as soon as it lies
  in the other shift (`apexJ_mem_defect`, `apexI_mem_defect`), and two
  coinciding apexes always do (`apex_eq_mem_defect`).
* **The charging lemma** (`charging`): the blocks `h + eⱼ + m·δᵢ`, `m < t`, of
  the exact-7 apexes in `𝒟` lie in `𝒟` and are pairwise disjoint, and they
  miss every exact-8 apex in `𝒟` that is not also an exact-7 apex.  Hence
  `β·W(Z₇ ∩ 𝒟) + W((Z₈ ∖ Z₇) ∩ 𝒟) ≤ W(𝒟)`, with `β = ∑_{m<t} rᵢ^m`.
* **Apexes are unusable** (`apexJ_of_part`, `apexI_of_part`): if a point
  `head + local`, with `head ∈ U` and `local` above `eⱼ` or `eᵢ`, equals an
  apex of `h`, then either it is the exact part at `h` itself or it lies
  in `𝒟`.

Everything here is order and arithmetic on `ι → ℕ`; the only group theory
enters later, as hypotheses.
-/

section

namespace Erdos274

namespace ApexCharging

open Set ExpWeight
open scoped ENNReal

variable {ι : Type*}

/-- The up-set generated by `H`: Mathlib's `upperClosure`, as a set. -/
abbrev up (H : Set (ι → ℕ)) : Set (ι → ℕ) := upperClosure H

theorem mem_up_of_mem {H : Set (ι → ℕ)} {h : ι → ℕ} (hh : h ∈ H) : h ∈ up H :=
  subset_upperClosure hh

/-- The up-set analogue of the finite union bound for a family of principal
upper sets. -/
theorem W_up_le [Fintype ι] {r : ι → ℝ≥0∞} (H₀ A : Finset (ι → ℕ)) :
    W r (up (H₀ : Set (ι → ℕ))) ≤ W r (up (A : Set (ι → ℕ))) +
      W r univ * ∑ h ∈ H₀ \ A, w r h := by
  classical
  have hsub : up (H₀ : Set (ι → ℕ)) ⊆ up (A : Set (ι → ℕ)) ∪ ⋃ h ∈ H₀ \ A, Ici h := by
    rintro z ⟨g, hg, hgz⟩
    by_cases hgA : g ∈ A
    · exact Or.inl ⟨g, hgA, hgz⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨g, Finset.mem_sdiff.2 ⟨hg, hgA⟩, hgz⟩)
  calc W r (up (H₀ : Set (ι → ℕ)))
      ≤ W r (up (A : Set (ι → ℕ))) + W r (⋃ h ∈ H₀ \ A, Ici h) :=
        (W_mono hsub).trans (W_union_le _ _)
    _ ≤ W r (up (A : Set (ι → ℕ))) + ∑ h ∈ H₀ \ A, W r (Ici h) := by
        gcongr
        exact ExpWeight.W_biUnion_le r _ _
    _ = W r (up (A : Set (ι → ℕ))) + W r univ * ∑ h ∈ H₀ \ A, w r h := by
        rw [Finset.mul_sum]
        simp only [W_Ici, mul_comm]


/-- Sol's defect set `𝒟 = ((U + e) ∩ (U + f)) ∖ (U + e + f)`. -/
def defect (U : Set (ι → ℕ)) (e f : ι → ℕ) : Set (ι → ℕ) :=
  (shift e U ∩ shift f U) \ shift (e + f) U

/-! ### Shifts of up-sets -/

theorem mem_shift_up {e z : ι → ℕ} {H : Set (ι → ℕ)} :
    z ∈ shift e (up H) ↔ ∃ h ∈ H, h + e ≤ z := by
  rw [mem_shift]
  constructor
  · rintro ⟨hez, h, hH, hle⟩
    refine ⟨h, hH, fun k ↦ ?_⟩
    have h1 := hez k
    have h2 := hle k
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
    omega
  · rintro ⟨h, hH, hle⟩
    refine ⟨fun k ↦ ?_, h, hH, fun k ↦ ?_⟩ <;>
    · have h1 := hle k
      simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢
      omega

/-- A point `head + local` with `head ∈ up H` and `local ≥ e` lies in
`up H + e`. -/
theorem add_mem_shift_up {H : Set (ι → ℕ)} {hd l e : ι → ℕ} (hhd : hd ∈ up H)
    (hle : e ≤ l) : hd + l ∈ shift e (up H) := by
  obtain ⟨g, hg, hgd⟩ := hhd
  exact mem_shift_up.2 ⟨g, hg, add_le_add hgd hle⟩

theorem shift_mono_up {H : Set (ι → ℕ)} {e e' : ι → ℕ} (h : e ≤ e') :
    shift e' (up H) ⊆ shift e (up H) := fun _ hz ↦ by
  obtain ⟨g, hg, hle⟩ := mem_shift_up.1 hz
  exact mem_shift_up.2 ⟨g, hg, (add_le_add le_rfl h).trans hle⟩

/-! ### Apexes -/

variable [DecidableEq ι] {i j : ι} {t : ℕ}

/-- Neither apex of a minimal head lies in `U + eᵢ + eⱼ`. -/
theorem apex_notMem_shift_add {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h : ι → ℕ} (hh : h ∈ H₀) :
    h + Pi.single j 1 ∉ shift (Pi.single i t + Pi.single j 1) (up H₀) ∧
      h + Pi.single i t ∉ shift (Pi.single i t + Pi.single j 1) (up H₀) := by
  constructor <;>
  · intro hz
    obtain ⟨k, hk, hle⟩ := mem_shift_up.1 hz
    have hkh : k ≤ h := fun m ↦ by
      change k m ≤ h m
      have := hle m
      simp only [Pi.add_apply, Pi.single_apply] at this
      split_ifs at this <;> omega
    have hne : k ≠ h := by
      rintro rfl
      have hi := hle i
      have hj := hle j
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
        Pi.single_eq_of_ne hij.symm] at hi hj
      omega
    exact hH₀ hk hh hne hkh

/-- An exact-7 apex in `U + eᵢ` lies in `𝒟`. -/
theorem apexJ_mem_defect {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h : ι → ℕ} (hh : h ∈ H₀)
    (hi : h + Pi.single j 1 ∈ shift (Pi.single i t) (up H₀)) :
    h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) :=
  ⟨⟨hi, add_mem_shift (mem_up_of_mem hh)⟩, (apex_notMem_shift_add hH₀ hij ht hh).1⟩

/-- An exact-8 apex in `U + eⱼ` lies in `𝒟`. -/
theorem apexI_mem_defect {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h : ι → ℕ} (hh : h ∈ H₀)
    (hj : h + Pi.single i t ∈ shift (Pi.single j 1) (up H₀)) :
    h + Pi.single i t ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) :=
  ⟨⟨add_mem_shift (mem_up_of_mem hh), hj⟩, (apex_notMem_shift_add hH₀ hij ht hh).2⟩

/-- A point that is both an exact-7 apex and an exact-8 apex lies in `𝒟`. -/
theorem apex_eq_mem_defect {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h h' : ι → ℕ} (hh : h ∈ H₀) (hh' : h' ∈ H₀)
    (heq : h + Pi.single j 1 = h' + Pi.single i t) :
    h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) :=
  apexJ_mem_defect hH₀ hij ht hh (heq ▸ add_mem_shift (mem_up_of_mem hh'))

/-! ### Apexes are unusable -/

omit [DecidableEq ι] in
/-- An antichain head below `h`, together with a pointwise lower bound on its
increment, forces equality in both summands. -/
theorem eq_of_up_antichain_add_eq {H₀ : Set (ι → ℕ)}
    (hH₀ : IsAntichain (· ≤ ·) H₀) {h hd l e : ι → ℕ}
    (hh : h ∈ H₀) (hhd : hd ∈ up H₀) (hle : e ≤ l) (hpt : hd + l = h + e) :
    hd = h ∧ l = e := by
  have hle' : hd ≤ h := fun m ↦ by
    apply Nat.le_of_add_le_add_right
    calc
      hd m + e m ≤ hd m + l m := Nat.add_le_add_left (hle m) _
      _ = h m + e m := congrFun hpt m
  obtain ⟨g, hg, hgd⟩ := hhd
  have hgh : g = h := by
    by_contra hne
    exact hH₀ hg hh hne (hgd.trans hle')
  subst hgh
  have hdh : hd = g := le_antisymm hle' hgd
  subst hdh
  exact ⟨rfl, add_left_cancel hpt⟩

/-- **An exact-7 apex is used only by the exact part at its head, or lies in
`𝒟`.**  If `hd + l = h + eⱼ` with `hd ∈ U`, `h` minimal and `l ≥ eⱼ` or
`l ≥ eᵢ`, then either `hd = h` and `l = eⱼ`, or the point is in `𝒟`. -/
theorem apexJ_of_part {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h hd l : ι → ℕ} (hh : h ∈ H₀) (hhd : hd ∈ up H₀)
    (hl : Pi.single j 1 ≤ l ∨ Pi.single i t ≤ l) (hpt : hd + l = h + Pi.single j 1) :
    (hd = h ∧ l = Pi.single j 1) ∨
      h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) := by
  rcases hl with hl | hl
  · left
    exact eq_of_up_antichain_add_eq hH₀ hh hhd hl hpt
  · right
    exact apexJ_mem_defect hH₀ hij ht hh (hpt ▸ add_mem_shift_up hhd hl)

/-- **An exact-8 apex is used only by the exact part at its head, or lies in
`𝒟`.** -/
theorem apexI_of_part {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h hd l : ι → ℕ} (hh : h ∈ H₀) (hhd : hd ∈ up H₀)
    (hl : Pi.single j 1 ≤ l ∨ Pi.single i t ≤ l) (hpt : hd + l = h + Pi.single i t) :
    (hd = h ∧ l = Pi.single i t) ∨
      h + Pi.single i t ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) := by
  rcases hl with hl | hl
  · right
    exact apexI_mem_defect hH₀ hij ht hh (hpt ▸ add_mem_shift_up hhd hl)
  · left
    exact eq_of_up_antichain_add_eq hH₀ hh hhd hl hpt

/-! ### Blocks below an apex -/

omit [DecidableEq ι] in
theorem shift_up_isUpperSet (H : Set (ι → ℕ)) (e : ι → ℕ) : IsUpperSet (shift e (up H)) :=
  fun _ _ hab hz ↦ by
    obtain ⟨g, hg, hle⟩ := mem_shift_up.1 hz
    exact mem_shift_up.2 ⟨g, hg, hle.trans hab⟩

/-- Two minimal heads that differ by a move along coordinate `i` are equal, and
so are the moves. -/
theorem eq_of_add_single_eq {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    {h h' : ι → ℕ} (hh : h ∈ H₀) (hh' : h' ∈ H₀) {m m' : ℕ}
    (heq : h + Pi.single i m = h' + Pi.single i m') : h = h' ∧ m = m' := by
  have hc : ∀ k, h k + (Pi.single i m : ι → ℕ) k = h' k + (Pi.single i m' : ι → ℕ) k :=
    fun k ↦ by simpa only [Pi.add_apply] using congrFun heq k
  have hci : h i + m = h' i + m' := by simpa using hc i
  rcases le_total m m' with hmm | hmm
  · have hle : h' ≤ h := fun k ↦ by
      change h' k ≤ h k
      have := hc k
      simp only [Pi.single_apply] at this
      split_ifs at this <;> omega
    by_cases hne : h' = h
    · subst hne; exact ⟨rfl, by omega⟩
    · exact absurd hle (hH₀ hh' hh hne)
  · have hle : h ≤ h' := fun k ↦ by
      change h k ≤ h' k
      have := hc k
      simp only [Pi.single_apply] at this
      split_ifs at this <;> omega
    by_cases hne : h = h'
    · subst hne; exact ⟨rfl, by omega⟩
    · exact absurd hle (hH₀ hh hh' hne)

/-- **The block of an exact-7 apex lies in `𝒟`.**  If `h + eⱼ ∈ 𝒟` then so is
`h + eⱼ + m·δᵢ` for every `m < t`. -/
theorem block_mem_defect {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) {h : ι → ℕ} (hh : h ∈ H₀)
    (hD : h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1))
    {m : ℕ} (hm : m < t) :
    h + Pi.single j 1 + Pi.single i m ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1) := by
  refine ⟨⟨shift_up_isUpperSet _ _ le_self_add hD.1.1, ?_⟩, ?_⟩
  · refine mem_shift_up.2 ⟨h, hh, fun k ↦ ?_⟩
    change h k + (Pi.single j 1 : ι → ℕ) k
      ≤ h k + (Pi.single j 1 : ι → ℕ) k + (Pi.single i m : ι → ℕ) k
    omega
  · intro hz
    obtain ⟨g, hg, hle⟩ := mem_shift_up.1 hz
    have hc : ∀ k, g k + ((Pi.single i t : ι → ℕ) k + (Pi.single j 1 : ι → ℕ) k)
        ≤ h k + (Pi.single j 1 : ι → ℕ) k + (Pi.single i m : ι → ℕ) k := fun k ↦ hle k
    have hgh : g ≤ h := fun k ↦ by
      change g k ≤ h k
      have := hc k
      simp only [Pi.single_apply] at this
      split_ifs at this <;> omega
    have hne : g ≠ h := by
      rintro rfl
      have := hc i
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
      omega
    exact hH₀ hg hh hne hgh

/-- **A block misses the exact-8 apexes.**  If `h + eⱼ ∈ 𝒟`, `0 < m`, and
`h + eⱼ + m·δᵢ = h' + eᵢ` for a minimal `h'`, we have a contradiction: the
witness of `h + eⱼ ∈ U + eᵢ` would sit strictly below `h'`. -/
theorem block_ne_apexI {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) {h h' : ι → ℕ} (hh' : h' ∈ H₀)
    (hD : h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1))
    {m : ℕ} (hm0 : 0 < m) (heq : h + Pi.single j 1 + Pi.single i m = h' + Pi.single i t) :
    False := by
  obtain ⟨g, hg, hle⟩ := mem_shift_up.1 hD.1.1
  have hc : ∀ k, g k + (Pi.single i t : ι → ℕ) k ≤ h k + (Pi.single j 1 : ι → ℕ) k :=
    fun k ↦ hle k
  have he : ∀ k, h k + (Pi.single j 1 : ι → ℕ) k + (Pi.single i m : ι → ℕ) k
      = h' k + (Pi.single i t : ι → ℕ) k :=
    fun k ↦ by simpa only [Pi.add_apply] using congrFun heq k
  have hgh : g ≤ h' := fun k ↦ by
    change g k ≤ h' k
    have h1 := hc k
    have h2 := he k
    simp only [Pi.single_apply] at h1 h2
    split_ifs at h1 h2 <;> omega
  have hne : g ≠ h' := by
    rintro rfl
    have h1 := hc i
    have h2 := he i
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1 h2
    omega
  exact hH₀ hg hh' hne hgh

/-! ### The exact inclusion–exclusion, and the charging lemma -/

variable [Fintype ι]

theorem w_single (r : ι → ℝ≥0∞) (i : ι) (m : ℕ) : w r (Pi.single i m) = r i ^ m := by
  rw [w, Finset.prod_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
    (by simp)]
  simp

omit [DecidableEq ι] in
/-- **`W((U+e) ∪ (U+f)) + W(𝒟) + w(e)w(f)W(U) = (w(e) + w(f))W(U)`**, for an
up-set generated by `H`.  This is Sol's identity `D₂₇ = (1/4)P − Pr(U ⊕ 𝓔₂₇)`
in reciprocal-mass form, with no truncation. -/
theorem W_shift_union_add_defect (r : ι → ℝ≥0∞) (H : Set (ι → ℕ)) (e f : ι → ℕ) :
    W r (shift e (up H) ∪ shift f (up H)) + W r (defect (up H) e f)
      + w r e * w r f * W r (up H) = (w r e + w r f) * W r (up H) := by
  have hsub : shift (e + f) (up H) ⊆ shift e (up H) ∩ shift f (up H) :=
    subset_inter (shift_mono_up le_self_add) (shift_mono_up le_add_self)
  have hinter : W r (shift e (up H) ∩ shift f (up H))
      = W r (shift (e + f) (up H)) + W r (defect (up H) e f) := by
    rw [defect, ← W_union_of_disjoint disjoint_sdiff_right, union_sdiff_cancel hsub]
  have h1 := W_union_add_inter (r := r) (shift e (up H)) (shift f (up H))
  rw [hinter, W_shift, W_shift, W_shift, w_add] at h1
  rw [add_mul, ← h1]
  ring

/-- **The charging lemma.**  Let `Z₇` be the exact-7 apexes of the minimal heads
outside `A`, and `Z₈` the exact-8 apexes of those outside `B`.  Every exact-7
apex in `𝒟` carries a whole block of `t` points of `𝒟`, of mass `β·w(apex)`
with `β = ∑_{m<t} rᵢ^m`; the blocks are disjoint, and they miss the exact-8
apexes in `𝒟` that are not exact-7 apexes.  So

    β·W(Z₇ ∩ 𝒟) + W((Z₈ ∖ Z₇) ∩ 𝒟) ≤ W(𝒟).

At `p = 7`, `β = 1 + 1/2 + 1/4 = 7/4`, which is Sol's constant. -/
theorem charging (r : ι → ℝ≥0∞) {H₀ A B : Finset (ι → ℕ)}
    (hH₀ : IsAntichain (· ≤ ·) (H₀ : Set (ι → ℕ))) (hij : i ≠ j) :
    (∑ m ∈ Finset.range t, r i ^ m)
        * W r (((H₀ \ A).image (· + Pi.single j 1) : Finset (ι → ℕ))
            ∩ defect (up H₀) (Pi.single i t) (Pi.single j 1))
      + W r ((((H₀ \ B).image (· + Pi.single i t) : Finset (ι → ℕ)) \
            ((H₀ \ A).image (· + Pi.single j 1) : Finset (ι → ℕ)))
            ∩ defect (up H₀) (Pi.single i t) (Pi.single j 1))
      ≤ W r (defect (up H₀) (Pi.single i t) (Pi.single j 1)) := by
  classical
  set D := defect (up (H₀ : Set (ι → ℕ))) (Pi.single i t) (Pi.single j 1) with hD
  set Z₇ := (H₀ \ A).image (· + Pi.single j 1) with hZ₇
  set Z₈ := (H₀ \ B).image (· + Pi.single i t) with hZ₈
  set X := Z₇.filter (· ∈ D) with hX
  set Y := (Z₈ \ Z₇).filter (· ∈ D) with hY
  set f : (ι → ℕ) × ℕ → ι → ℕ := fun p ↦ p.1 + Pi.single i p.2 with hf
  set Bl := (X ×ˢ Finset.range t).image f with hBl
  have hXcoe : (X : Set (ι → ℕ)) = (Z₇ : Set (ι → ℕ)) ∩ D := by
    ext x; simp [hX]
  have hYcoe : (Y : Set (ι → ℕ)) = ((Z₈ : Set (ι → ℕ)) \ Z₇) ∩ D := by
    ext x; simp [hY, and_assoc]
  have hXmem : ∀ x ∈ X, ∃ h ∈ H₀, x = h + Pi.single j 1 ∧ x ∈ D := by
    intro x hx
    obtain ⟨hxZ, hxD⟩ := Finset.mem_filter.1 hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hxZ
    exact ⟨h, (Finset.mem_sdiff.1 hh).1, rfl, hxD⟩
  have hinj : Set.InjOn f (X ×ˢ Finset.range t : Finset _) := by
    rintro ⟨x, m⟩ hp ⟨x', m'⟩ hp' hfe
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp hp'
    obtain ⟨h, hh, rfl, -⟩ := hXmem x hp.1
    obtain ⟨h', hh', rfl, -⟩ := hXmem x' hp'.1
    have : h + Pi.single i m = h' + Pi.single i m' := by
      have := hfe
      simp only [hf] at this
      rw [add_right_comm, add_right_comm h'] at this
      exact add_right_cancel this
    obtain ⟨rfl, rfl⟩ := eq_of_add_single_eq hH₀ hh hh' this
    rfl
  have hBlD : (Bl : Set (ι → ℕ)) ⊆ D := by
    intro z hz
    obtain ⟨⟨x, m⟩, hp, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hx, hm⟩ := Finset.mem_product.1 hp
    obtain ⟨h, hh, rfl, hxD⟩ := hXmem x hx
    exact block_mem_defect hH₀ hij hh hxD (Finset.mem_range.1 hm)
  have hdisj : Disjoint (Bl : Set (ι → ℕ)) (Y : Set (ι → ℕ)) := by
    rw [Set.disjoint_left]
    intro z hz hzY
    obtain ⟨⟨x, m⟩, hp, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hx, hm⟩ := Finset.mem_product.1 hp
    obtain ⟨h, hh, rfl, hxD⟩ := hXmem x hx
    obtain ⟨hzZ, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hzY)
    obtain ⟨hz8, hz7⟩ := Finset.mem_sdiff.1 hzZ
    obtain ⟨h', hh', he⟩ := Finset.mem_image.1 hz8
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · apply hz7
      simp only [hf, Pi.single_zero, add_zero]
      exact (Finset.mem_filter.1 hx).1
    · exact block_ne_apexI hH₀ hij (Finset.mem_sdiff.1 hh').1 hxD hm0 he.symm
  have hWBl : W r (Bl : Set (ι → ℕ))
      = (∑ m ∈ Finset.range t, r i ^ m) * W r (X : Set (ι → ℕ)) := by
    rw [W_finset, W_finset, Finset.sum_image hinj, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hf, w_add, w_single, mul_comm, Finset.sum_mul]
  calc (∑ m ∈ Finset.range t, r i ^ m) * W r ((Z₇ : Set (ι → ℕ)) ∩ D)
        + W r (((Z₈ : Set (ι → ℕ)) \ Z₇) ∩ D)
      = W r (Bl : Set (ι → ℕ)) + W r (Y : Set (ι → ℕ)) := by rw [hWBl, hXcoe, hYcoe]
    _ = W r ((Bl : Set (ι → ℕ)) ∪ Y) := (W_union_of_disjoint hdisj).symm
    _ ≤ W r D := W_mono (Set.union_subset hBlD (by rw [hYcoe]; exact Set.inter_subset_right))


end ApexCharging

end Erdos274
end

-- ===== KnownCases/Solvable/GeometricShadow/UpSet.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-! # Divisor-closed events for truncated geometric weights -/

section

namespace Erdos274
namespace GeometricShadow

open Finset
open Classical in
/-- The event `Z ∈ U` of §9.22 §2, realised on the sample space `r.divisors`:
those `d ∣ r` dividing one of the shadow sizes `s ∈ S`. -/
noncomputable def upSet (r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  r.divisors.filter fun d ↦ ∃ s ∈ S, d ∣ s

theorem mem_upSet {r d : ℕ} {S : Finset ℕ} :
    d ∈ upSet r S ↔ d ∈ r.divisors ∧ ∃ s ∈ S, d ∣ s := by
  classical
  simp only [upSet, Finset.mem_filter]

/-- The event is the divisor closure of the shadow sizes — which is exactly
what `divisorMass` measures. -/
theorem upSet_eq_divisorClosure {r : ℕ} {S : Finset ℕ} (hr : r ≠ 0)
    (hS : ∀ s ∈ S, s ∣ r) : upSet r S = divisorClosure S := by
  ext d
  simp only [mem_upSet, divisorClosure, Finset.mem_biUnion]
  constructor
  · rintro ⟨-, s, hsS, hds⟩
    refine ⟨s, hsS, Nat.mem_divisors.mpr ⟨hds, ?_⟩⟩
    rintro rfl
    exact hr (Nat.eq_zero_of_zero_dvd (hS 0 hsS))
  · rintro ⟨s, hsS, hd⟩
    rw [Nat.mem_divisors] at hd
    exact ⟨Nat.mem_divisors.mpr ⟨hd.1.trans (hS s hsS), hr⟩, s, hsS, hd.1⟩

/-- The event is upward closed in the geometric coordinates `y = v(r) − v(d)`,
i.e. downward closed under divisibility of `d`. -/
theorem upSet_dvd_closed {r d e : ℕ} {S : Finset ℕ} (hd : d ∈ upSet r S) (he : e ∣ d) :
    e ∈ upSet r S := by
  rw [mem_upSet] at hd ⊢
  obtain ⟨hdr, s, hsS, hds⟩ := hd
  rw [Nat.mem_divisors] at hdr
  exact ⟨Nat.mem_divisors.mpr ⟨he.trans hdr.1, hdr.2⟩, s, hsS, he.trans hds⟩

/-- The event in head form: with `sⱼ = r / hⱼ`, the event `Z ∈ U` is
`∃ j, hⱼ · d ∣ r`, manifestly the upward closure of the `v(hⱼ)`. -/
theorem mem_upSet_heads {r d : ℕ} {H : Finset ℕ} (hr : r ≠ 0) (hH : ∀ h ∈ H, h ∣ r) :
    d ∈ upSet r (H.image fun h ↦ r / h) ↔ d ∣ r ∧ ∃ h ∈ H, h * d ∣ r := by
  rw [mem_upSet, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdr, -⟩, s, hs, hds⟩
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨hdr, h, hh, (Nat.dvd_div_iff_mul_dvd (hH h hh)).mp hds⟩
  · rintro ⟨hdr, h, hh, hhd⟩
    exact ⟨⟨hdr, hr⟩, r / h, Finset.mem_image_of_mem _ hh,
      (Nat.dvd_div_iff_mul_dvd (hH h hh)).mpr hhd⟩


end GeometricShadow
end Erdos274
end

-- ===== KnownCases/Solvable/DivisorWeight.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-!
# Lemma O in the untruncated weight

`DECISION_LOG` D98 §14.  `SevenClosure.closure_ineq` takes Lemma O in the
form `W(up H₀) ≤ Π·ν`, for the **untruncated** weight of `ExpWeight`.  The
group side produces it in the divisor form `μ(D(S)) ≤ |Ω|`
(`QuotientShadow.divisorMass_le_ncard_shadows`).  This file is the exact
dictionary between the two.

Fix primes `q : ι → ℕ`, injective, and the ratios `rᵢ = 1/qᵢ` (`ratio`).
A positive integer all of whose primes are among the `qᵢ` is `Smooth`; its
exponent vector is `vec q d`, with `vᵢ(d) = v_{qᵢ}(d)`.

* **The dictionary.**  `vec_mul`: `v(ab) = v(a) + v(b)`.  `vec_le_iff`:
  `v(a) ≤ v(b) ↔ a ∣ b`.  `w_vec`: `w(v(d)) = 1/d`.  `W_univ_ratio`:
  `W(ℕ^ι) = Π`, the Mertens product `∏ qᵢ/(qᵢ − 1)` (`PiN`).
* **Truncation is exact on up-sets.**  Fix `n`.  The map `z ↦ z ⊓ v(n)`
  has fibres `fib`, one over each divisor `e ∣ n` (`W_eq_sum_fib`).  The
  fibre over `v(e)` is a product set, and its mass is `Π·φ(n/e)/n`
  (`W_fib_vec`).  This is the untruncated reading of (5.2).
* **Lemma O** (`W_up_heads`).  For heads `H` dividing `n`,

      W(up v(H)) = Π · μ(D({n/h : h ∈ H})) / n,

  an identity.  With Lemma O's `μ(D(S)) ≤ N` it gives `W(up v(H)) ≤ Π·N/n`
  (`W_up_heads_le`), which is the shape `closure_ineq` consumes.

No constant enters: `Π` is `W_univ`, and `φ` comes from
`Nat.totient_eq_mul_prod_factors`.
-/

section

namespace Erdos274

namespace DivisorWeight

open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal

variable {ι : Type*}

/-- The exponent vector `vᵢ(d) = v_{qᵢ}(d)`. -/
def vec (q : ι → ℕ) (d : ℕ) : ι → ℕ := fun i ↦ d.factorization (q i)

/-- The ratios `1/qᵢ`, as `ℝ≥0`. -/
noncomputable def ratioN (q : ι → ℕ) (i : ι) : ℝ≥0 := (q i : ℝ≥0)⁻¹

/-- The ratios `1/qᵢ`, as `ℝ≥0∞`. -/
noncomputable def ratio (q : ι → ℕ) (i : ι) : ℝ≥0∞ := ratioN q i

/-- `d` is `q`-smooth: nonzero, with every prime factor among the `qᵢ`. -/
def Smooth (q : ι → ℕ) (d : ℕ) : Prop := d ≠ 0 ∧ ∀ p ∈ d.primeFactors, ∃ i, q i = p

variable {q : ι → ℕ}

theorem Smooth.of_dvd {n d : ℕ} (hn : Smooth q n) (hd : d ∣ n) : Smooth q d :=
  ⟨ne_zero_of_dvd_ne_zero hn.1 hd, fun p hp ↦ hn.2 p (Nat.primeFactors_mono hd hn.1 hp)⟩

/-- Products of `q`-smooth positive integers remain `q`-smooth. -/
theorem Smooth.mul {a b : ℕ} (ha : Smooth q a) (hb : Smooth q b) : Smooth q (a * b) := by
  refine ⟨Nat.mul_ne_zero ha.1 hb.1, fun p hp ↦ ?_⟩
  rw [Nat.primeFactors_mul ha.1 hb.1, Finset.mem_union] at hp
  rcases hp with hp | hp
  · exact ha.2 p hp
  · exact hb.2 p hp

theorem vec_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : vec q (a * b) = vec q a + vec q b := by
  funext i
  simp [vec, Nat.factorization_mul ha hb]

theorem ratioN_lt_one (hq : ∀ i, (q i).Prime) (i : ι) : ratioN q i < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (hq i).one_lt)

theorem ratio_ne_top (i : ι) : ratio q i ≠ ⊤ := ENNReal.coe_ne_top

theorem ratio_ne_zero (hq : ∀ i, (q i).Prime) (i : ι) : ratio q i ≠ 0 := by
  rw [ratio, ENNReal.coe_ne_zero, ratioN]
  exact inv_ne_zero (by exact_mod_cast (hq i).ne_zero)

theorem one_sub_ratio_inv (hq : ∀ i, (q i).Prime) (i : ι) :
    (1 - ratio q i)⁻¹ = (((1 - ratioN q i)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have h1 : (1 : ℝ≥0) - ratioN q i ≠ 0 := (tsub_pos_of_lt (ratioN_lt_one hq i)).ne'
  rw [ratio, ← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_inv h1]

theorem coe_one_sub_ratioN (hq : ∀ i, (q i).Prime) (i : ι) :
    ((1 - ratioN q i : ℝ≥0) : ℝ) = 1 - (q i : ℝ)⁻¹ := by
  rw [NNReal.coe_sub (ratioN_lt_one hq i).le]
  simp [ratioN]

/-- **Divisibility is the order on exponent vectors.** -/
theorem vec_le_iff {a b : ℕ} (ha : Smooth q a) (hb : b ≠ 0) : vec q a ≤ vec q b ↔ a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha.1 hb]
  constructor
  · intro h
    refine Finsupp.le_def.mpr fun p ↦ ?_
    by_cases hp : p ∈ a.primeFactors
    · obtain ⟨i, rfl⟩ := ha.2 p hp
      exact h i
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      rw [hp]
      exact Nat.zero_le _
  · intro h i
    exact Finsupp.le_def.mp h (q i)

/-! ### The truncation fibres -/

/-- The fibre of the truncation `z ↦ z ⊓ v` over `b`. -/
def fib (v b : ι → ℕ) : Set (ι → ℕ) := {z | ∀ i, min (z i) (v i) = b i}

theorem fib_eq_shift {v b : ι → ℕ} (hb : b ≤ v) :
    fib v b = shift b (univ.pi fun i ↦ if b i < v i then {0} else univ) := by
  ext z
  simp only [fib, mem_shift, mem_univ_pi]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have : min (z i) (v i) = b i := h i
      change b i ≤ z i
      omega
    · have h1 : min (z i) (v i) = b i := h i
      have h2 : b i ≤ v i := hb i
      split_ifs with hi
      · simp only [Pi.sub_apply, mem_singleton_iff]
        omega
      · exact mem_univ _
  · rintro ⟨h1, h2⟩ i
    have h3 : b i ≤ z i := h1 i
    have h4 : b i ≤ v i := hb i
    have h5 := h2 i
    split_ifs at h5 with hi
    · simp only [Pi.sub_apply, mem_singleton_iff] at h5
      omega
    · omega

/-- The primes of `n/e` are the coordinates where `v(e) < v(n)`. -/
theorem primeFactors_div [Fintype ι] {n e : ℕ} (hn : Smooth q n) (he : e ∣ n) :
    (n / e).primeFactors = (Finset.univ.filter fun i ↦ vec q e i < vec q n i).image q := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_div he,
    Finsupp.tsub_apply, Finset.mem_image]
  constructor
  · intro h
    have hp : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    obtain ⟨i, rfl⟩ := hn.2 p hp
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [vec]; omega⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have := (Finset.mem_filter.mp hi).2
    simp only [vec] at this
    omega

variable [Fintype ι]

/-- The Mertens product `Π = ∏ (1 − 1/qᵢ)⁻¹`, as `ℝ≥0`. -/
noncomputable def PiN (q : ι → ℕ) : ℝ≥0 := ∏ i, (1 - ratioN q i)⁻¹

/-- The mass of a fibre: `w(b)·∏_{bᵢ = vᵢ} (1 − rᵢ)⁻¹`. -/
theorem W_fib {v b : ι → ℕ} (hb : b ≤ v) (r : ι → ℝ≥0∞) :
    W r (fib v b) = w r b * ∏ i, if b i < v i then 1 else (1 - r i)⁻¹ := by
  rw [fib_eq_shift hb, W_shift, W_pi]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · have h0 : ∀ m ≠ 0, ({0} : Set ℕ).indicator (fun x ↦ r i ^ x) m = 0 :=
      fun m hm ↦ indicator_of_notMem (by simpa using hm) _
    rw [tsum_eq_single 0 h0]
    simp
  · simp [ENNReal.tsum_geometric]

section Primes

variable (hq : ∀ i, (q i).Prime)
include hq

/-- **`W(ℕ^ι) = Π`.** -/
theorem W_univ_ratio : W (ratio q) univ = (PiN q : ℝ≥0∞) := by
  rw [W_univ, PiN, ENNReal.ofNNReal_finsetProd]
  exact Finset.prod_congr rfl fun i _ ↦ one_sub_ratio_inv hq i

theorem factorization_prod_pow (a : ι → ℕ) :
    (∏ i, q i ^ a i).factorization = ∑ i, Finsupp.single (q i) (a i) := by
  rw [Nat.factorization_prod fun i _ ↦ pow_ne_zero _ (hq i).ne_zero]
  exact Finset.sum_congr rfl fun i _ ↦ (hq i).factorization_pow

theorem prod_pow_ne_zero (a : ι → ℕ) : ∏ i, q i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hq i).ne_zero

variable (hqi : Function.Injective q)
include hqi

theorem factorization_prod_pow_apply (a : ι → ℕ) (j : ι) :
    (∏ i, q i ^ a i).factorization (q j) = a j := by
  rw [factorization_prod_pow hq, Finsupp.finsetSum_apply,
    Finset.sum_eq_single j (fun i _ hij ↦ by simp [hqi.eq_iff, hij]) (by simp)]
  simp

/-- The exponent vector of `∏ qᵢ^{aᵢ}` is `a`. -/
theorem vec_prod_pow (a : ι → ℕ) : vec q (∏ i, q i ^ a i) = a :=
  funext (factorization_prod_pow_apply hq hqi a)

/-- A smooth number is the product of its prime powers. -/
theorem prod_pow_vec {d : ℕ} (hd : Smooth q d) : ∏ i, q i ^ vec q d i = d := by
  refine Nat.eq_of_factorization_eq (prod_pow_ne_zero hq _) hd.1 fun p ↦ ?_
  by_cases hp : ∃ i, q i = p
  · obtain ⟨j, rfl⟩ := hp
    rw [factorization_prod_pow_apply hq hqi]
    rfl
  · push Not at hp
    rw [factorization_prod_pow hq, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun i _ ↦ by simp [hp i]]
    refine (Finsupp.notMem_support_iff.mp fun h ↦ ?_).symm
    rw [Nat.support_factorization] at h
    obtain ⟨i, hi⟩ := hd.2 p h
    exact hp i hi

omit [Fintype ι] in
theorem vec_injOn [Finite ι] {a b : ℕ} (ha : Smooth q a) (hb : Smooth q b)
    (h : vec q a = vec q b) : a = b := by
  have := Fintype.ofFinite ι
  rw [← prod_pow_vec hq hqi ha, ← prod_pow_vec hq hqi hb, h]

omit [Fintype ι] in
/-- The exponent vector of a prime power `qᵢ^k` is `k·δᵢ`. -/
theorem vec_pow [DecidableEq ι] (i : ι) (k : ℕ) : vec q (q i ^ k) = Pi.single i k := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [vec, (hq j).factorization_pow]
  · simp [vec, (hq i).factorization_pow, hqi.eq_iff, hji]

omit [Fintype ι] hqi in
theorem smooth_pow (i : ι) (k : ℕ) : Smooth q (q i ^ k) := by
  refine ⟨pow_ne_zero _ (hq i).ne_zero, fun p hp ↦ ⟨i, ?_⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hp
  · rw [Nat.primeFactors_pow _ hk.ne', (hq i).primeFactors, Finset.mem_singleton] at hp
    exact hp.symm

omit hq hqi in
/-- The weight in `ℝ≥0`: `w(b) = 1/∏ qᵢ^{bᵢ}`. -/
theorem w_ratio (b : ι → ℕ) :
    w (ratio q) b = ((((∏ i, q i ^ b i : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ENNReal.ofNNReal_finsetProd, w]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ratio, ratioN, Nat.cast_pow, ← ENNReal.coe_pow, inv_pow]

/-- **`w(v(d)) = 1/d`.** -/
theorem w_vec {d : ℕ} (hd : Smooth q d) :
    w (ratio q) (vec q d) = ((((d : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [w_ratio, prod_pow_vec hq hqi hd]

theorem mem_fib_prod {n : ℕ} (hn : Smooth q n) (z : ι → ℕ) :
    (∏ i, q i ^ min (z i) (vec q n i)) ∈ n.divisors ∧
      z ∈ fib (vec q n) (vec q (∏ i, q i ^ min (z i) (vec q n i))) := by
  refine ⟨Nat.mem_divisors.mpr ⟨?_, hn.1⟩, ?_⟩
  · conv_rhs => rw [← prod_pow_vec hq hqi hn]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow _ (min_le_right _ _)
  · intro i
    rw [vec_prod_pow hq hqi]

omit [Fintype ι] in
theorem eq_of_mem_fib [Finite ι] {n e e' : ℕ} (hn : Smooth q n) (he : e ∈ n.divisors)
    (he' : e' ∈ n.divisors) {z : ι → ℕ} (hz : z ∈ fib (vec q n) (vec q e))
    (hz' : z ∈ fib (vec q n) (vec q e')) : e = e' :=
  vec_injOn hq hqi (hn.of_dvd (Nat.dvd_of_mem_divisors he))
    (hn.of_dvd (Nat.dvd_of_mem_divisors he')) (funext fun i ↦ (hz i).symm.trans (hz' i))

/-- **The fibres partition `ℕ^ι`**, one for each divisor of `n`. -/
theorem W_eq_sum_fib {n : ℕ} (hn : Smooth q n) (r : ι → ℝ≥0∞) (S : Set (ι → ℕ)) :
    W r S = ∑ e ∈ n.divisors, W r (S ∩ fib (vec q n) (vec q e)) := by
  simp only [W]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
  refine tsum_congr fun z ↦ ?_
  obtain ⟨he₀, hz⟩ := mem_fib_prod hq hqi hn z
  rw [Finset.sum_eq_single _ (fun e he hne ↦ indicator_of_notMem
    (fun h ↦ hne (eq_of_mem_fib hq hqi hn he he₀ h.2 hz)) _) (fun h ↦ absurd he₀ h)]
  by_cases hS : z ∈ S
  · rw [indicator_of_mem hS, indicator_of_mem (mem_inter hS hz)]
  · rw [indicator_of_notMem hS, indicator_of_notMem fun h ↦ hS h.1]

/-- **The mass of the fibre over `v(e)` is `Π·φ(n/e)/n`.** -/
theorem W_fib_vec {n e : ℕ} (hn : Smooth q n) (he : e ∣ n) :
    W (ratio q) (fib (vec q n) (vec q e)) =
      (((PiN q * (n / e).totient / n : ℝ≥0)) : ℝ≥0∞) := by
  have hle : vec q e ≤ vec q n := (vec_le_iff (hn.of_dvd he) hn.1).mpr he
  rw [W_fib hle, w_vec hq hqi (hn.of_dvd he)]
  have hite : ∀ i, (if vec q e i < vec q n i then 1 else (1 - ratio q i)⁻¹) =
      (((if vec q e i < vec q n i then 1 else (1 - ratioN q i)⁻¹ : ℝ≥0)) : ℝ≥0∞) := fun i ↦ by
    split_ifs
    · rfl
    · exact one_sub_ratio_inv hq i
  simp only [hite]
  rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj]
  -- the identity in `ℝ`
  set m := n / e with hm
  have he0 : e ≠ 0 := (hn.of_dvd he).1
  have hnem : n = e * m := (Nat.mul_div_cancel' he).symm
  have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hnem; exact hn.1 hnem
  have hx : ∀ i, (1 : ℝ) - (q i : ℝ)⁻¹ ≠ 0 := fun i ↦ by
    have : (1 : ℝ) < q i := by exact_mod_cast (hq i).one_lt
    have : (q i : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
    linarith
  have hφ : (m.totient : ℝ) =
      m * ∏ i ∈ Finset.univ.filter fun i ↦ vec q e i < vec q n i, (1 - (q i : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors m)
    push_cast at h
    rw [h, primeFactors_div hn he, Finset.prod_image fun i _ j _ hij ↦ hqi hij]
  have hsplit : ∏ i, (if vec q e i < vec q n i then (1 : ℝ) else (1 - (q i : ℝ)⁻¹)⁻¹) =
      (∏ i, (1 - (q i : ℝ)⁻¹)⁻¹) *
        ∏ i ∈ Finset.univ.filter fun i ↦ vec q e i < vec q n i, (1 - (q i : ℝ)⁻¹) := by
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [inv_mul_cancel₀ (hx i)]
    · rw [mul_one]
  have hprod : ∀ i, (((if vec q e i < vec q n i then 1 else (1 - ratioN q i)⁻¹ : ℝ≥0)) : ℝ) =
      if vec q e i < vec q n i then (1 : ℝ) else (1 - (q i : ℝ)⁻¹)⁻¹ := fun i ↦ by
    split_ifs
    · rfl
    · rw [NNReal.coe_inv, coe_one_sub_ratioN hq]
  simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_prod, NNReal.coe_div, hprod,
    NNReal.coe_natCast, PiN, coe_one_sub_ratioN hq]
  rw [hsplit, hφ, hnem]
  push_cast
  have he0' : (e : ℝ) ≠ 0 := by exact_mod_cast he0
  have hm0' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  field_simp

end Primes

/-! ### Lemma O -/

/-- The divisor-mass side of the identity: summing `φ(n/e)` over the divisors
`e ∣ n` above some head is `μ(D({n/h}))`. -/
theorem sum_totient_heads {n : ℕ} (hn : n ≠ 0) (H : Finset ℕ) (hH : ∀ h ∈ H, h ∣ n) :
    ∑ e ∈ n.divisors, (if ∃ h ∈ H, h ∣ e then (n / e).totient else 0) =
      divisorMass (H.image (n / ·)) := by
  classical
  have hS : ∀ s ∈ H.image (n / ·), s ∣ n := by
    intro s hs
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
    exact Nat.div_dvd_of_dvd (hH h hh)
  have h1 : ∑ e ∈ n.divisors, (if ∃ h ∈ H, h ∣ e then (n / e).totient else 0) =
      ∑ d ∈ n.divisors, (if ∃ h ∈ H, h ∣ n / d then d.totient else 0) := by
    rw [← Nat.sum_div_divisors n (fun d ↦ if ∃ h ∈ H, h ∣ n / d then d.totient else 0)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hn]
  rw [h1, ← Finset.sum_filter, divisorMass, mass, ← upSet_eq_divisorClosure hn hS]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d
  rw [Finset.mem_filter, mem_upSet_heads hn hH, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, h, hh, hhd⟩
    exact ⟨hd, h, hh, by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd hd).mp hhd⟩
  · rintro ⟨hd, h, hh, hhd⟩
    exact ⟨⟨hd, hn⟩, h, hh, (Nat.dvd_div_iff_mul_dvd hd).mpr (by rw [mul_comm]; exact hhd)⟩

/-- A point of a fibre dominates a head exactly when the fibre's label does. -/
theorem up_inter_fib {n e : ℕ} (hn : Smooth q n) (he : e ∣ n) (H : Finset ℕ)
    (hH : ∀ h ∈ H, h ∣ n) :
    up (H.image (vec q) : Set (ι → ℕ)) ∩ fib (vec q n) (vec q e) =
      if ∃ h ∈ H, h ∣ e then fib (vec q n) (vec q e) else ∅ := by
  classical
  have key : ∀ z ∈ fib (vec q n) (vec q e),
      z ∈ up (H.image (vec q) : Set (ι → ℕ)) ↔ ∃ h ∈ H, h ∣ e := by
    intro z hz
    simp only [up, SetLike.mem_coe, mem_upperClosure, Finset.coe_image, mem_image]
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, hle⟩
      refine ⟨h, hh, (vec_le_iff (hn.of_dvd (hH h hh)) (hn.of_dvd he).1).mp fun i ↦ ?_⟩
      have h1 : vec q h i ≤ z i := hle i
      have h2 : vec q h i ≤ vec q n i :=
        (vec_le_iff (hn.of_dvd (hH h hh)) hn.1).mpr (hH h hh) i
      have h3 : min (z i) (vec q n i) = vec q e i := hz i
      change vec q h i ≤ vec q e i
      omega
    · rintro ⟨h, hh, hhe⟩
      refine ⟨_, ⟨h, hh, rfl⟩, fun i ↦ ?_⟩
      have h1 : vec q h i ≤ vec q e i :=
        (vec_le_iff (hn.of_dvd (hH h hh)) (hn.of_dvd he).1).mpr hhe i
      have h3 : min (z i) (vec q n i) = vec q e i := hz i
      change vec q h i ≤ z i
      omega
  split_ifs with hP
  · exact inter_eq_right.mpr fun z hz ↦ (key z hz).mpr hP
  · exact eq_empty_of_forall_notMem fun z hz ↦ hP ((key z hz.2).mp hz.1)

section LemmaO

variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi

/-- **Lemma O, untruncated.**  `W(up v(H)) = Π·μ(D({n/h}))/n`. -/
theorem W_up_heads {n : ℕ} (hn : Smooth q n) (H : Finset ℕ) (hH : ∀ h ∈ H, h ∣ n) :
    W (ratio q) (up (H.image (vec q) : Set (ι → ℕ))) =
      (PiN q : ℝ≥0∞) * (divisorMass (H.image (n / ·)) : ℝ≥0∞) / n := by
  classical
  rw [W_eq_sum_fib hq hqi hn, ← sum_totient_heads hn.1 H hH]
  have hterm : ∀ e ∈ n.divisors,
      W (ratio q) (up (H.image (vec q) : Set (ι → ℕ)) ∩ fib (vec q n) (vec q e)) =
        (PiN q : ℝ≥0∞) *
          (((if ∃ h ∈ H, h ∣ e then (n / e).totient else 0 : ℕ)) : ℝ≥0∞) / n := by
    intro e he
    have hed := Nat.dvd_of_mem_divisors he
    rw [up_inter_fib hn hed H hH]
    split_ifs
    · rw [W_fib_vec hq hqi hn hed, ENNReal.coe_div (by exact_mod_cast hn.1), ENNReal.coe_mul]
      simp
    · simp
  rw [Finset.sum_congr rfl hterm, Nat.cast_sum]
  simp only [ENNReal.div_eq_inv_mul, Finset.mul_sum]

/-- **Lemma O, untruncated, as an inequality**: a divisor-mass bound
`μ(D({n/h})) ≤ N` gives `W(up v(H)) ≤ Π·N/n`. -/
theorem W_up_heads_le {n N : ℕ} (hn : Smooth q n) (H : Finset ℕ) (hH : ∀ h ∈ H, h ∣ n)
    (hμ : divisorMass (H.image (n / ·)) ≤ N) :
    W (ratio q) (up (H.image (vec q) : Set (ι → ℕ))) ≤ (PiN q : ℝ≥0∞) * N / n := by
  rw [W_up_heads hq hqi hn H hH]
  gcongr

end LemmaO

end DivisorWeight

end Erdos274
end

-- ===== KnownCases/Solvable/CoveringWeights.lean =====
/-
Copyright (c) 2026 Murali Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Murali Menon
-/



/-! # Generic covering-weight bridge used by solvable closures -/

section

namespace Erdos274
namespace SevenJoin

open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise

universe u v
/-! ### Heads, local indices and fibre counts -/

section Covering

variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)

/-- The local index `ℓⱼ = [F : Hⱼ ⊓ F]`. -/
noncomputable def loc (j : κ) : ℕ := (C.parts j).relIndex F

/-- The head `hⱼ = [G : F]/sⱼ`. -/
noncomputable def head (j : κ) : ℕ := F.index / sz C F j

omit [Fintype G] in
theorem card_inf_mul_loc (j : κ) :
    Nat.card (C.parts j ⊓ F : Subgroup G) * loc C F j = Nat.card F := by
  have h := Subgroup.relIndex_inf_mul_relIndex (⊥ : Subgroup G) (C.parts j) F
  rwa [bot_inf_eq, Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at h

omit [Fintype G] in
theorem loc_dvd_card (j : κ) : loc C F j ∣ Nat.card G :=
  (Subgroup.relIndex_dvd_card _ _).trans (Subgroup.card_subgroup_dvd_card F)

omit [Fintype G] in
/-- **The fibre count as an index sum**: `|Ω|/[G:F] ≤ ∑_{j∈T} 1/[G:Hⱼ]`. -/
theorem ncard_div_le [Finite G] (Ω : Set (G ⧸ F)) (T : Finset κ)
    (hΩ : Nat.card F * Ω.ncard ≤ ∑ j ∈ T, Nat.card (C.parts j)) :
    ((Ω.ncard : ℝ≥0) / F.index : ℝ≥0) ≤ ∑ j ∈ T, ((C.parts j).index : ℝ≥0)⁻¹ := by
  rw [← NNReal.coe_le_coe]
  push_cast
  have hn0 : (0 : ℝ) < F.index := by
    exact_mod_cast Nat.pos_of_ne_zero F.index_ne_zero_of_finite
  have hG : (Nat.card F : ℝ) * F.index = Nat.card G := by
    exact_mod_cast Subgroup.card_mul_index F
  have hterm : ∀ j, ((C.parts j).index : ℝ)⁻¹ = Nat.card (C.parts j) / Nat.card G := fun j ↦ by
    have h : (Nat.card (C.parts j) : ℝ) * (C.parts j).index = Nat.card G := by
      exact_mod_cast (C.parts j).card_mul_index
    have hi : ((C.parts j).index : ℝ) ≠ 0 := by
      exact_mod_cast (C.parts j).index_ne_zero_of_finite
    have hc : (Nat.card (C.parts j) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := C.parts j)).ne'
    rw [← h]
    field_simp
  simp only [hterm, ← Finset.sum_div]
  have hΩ' : (Nat.card F : ℝ) * Ω.ncard ≤ ∑ j ∈ T, (Nat.card (C.parts j) : ℝ) := by
    exact_mod_cast hΩ
  have hG0 : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_div_iff₀ hn0 hG0, ← hG]
  calc (Ω.ncard : ℝ) * (Nat.card F * F.index) = (Nat.card F * Ω.ncard) * F.index := by ring
    _ ≤ (∑ j ∈ T, (Nat.card (C.parts j) : ℝ)) * F.index := by gcongr

variable [F.Normal]

theorem head_mul_sz (j : κ) : head C F j * sz C F j = F.index :=
  Nat.div_mul_cancel (sz_dvd_index C F j)

theorem head_dvd_index (j : κ) : head C F j ∣ F.index :=
  Dvd.intro _ (head_mul_sz C F j)

theorem index_div_head (j : κ) : F.index / head C F j = sz C F j :=
  Nat.div_div_self (sz_dvd_index C F j) F.index_ne_zero_of_finite

/-- **`[G : Hⱼ] = hⱼ·ℓⱼ`**, the second isomorphism theorem in index form. -/
theorem index_eq_head_mul_loc (j : κ) : (C.parts j).index = head C F j * loc C F j := by
  have h1 := card_eq_mul_sz C F j
  have h2 := card_inf_mul_loc C F j
  have h3 := Subgroup.card_mul_index F
  have h4 := (C.parts j).card_mul_index
  have hs0 := sz_pos C F j
  have hI0 : 0 < Nat.card (C.parts j ⊓ F : Subgroup G) := Nat.card_pos
  obtain ⟨c, hc⟩ := sz_dvd_index C F j
  have hhead : head C F j = c := by rw [head, hc, Nat.mul_div_cancel_left _ hs0]
  rw [hhead]
  refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hI0 hs0) ?_
  calc Nat.card (C.parts j ⊓ F : Subgroup G) * sz C F j * (C.parts j).index
      = Nat.card (C.parts j) * (C.parts j).index := by rw [h1]
    _ = Nat.card F * F.index := by rw [h4, h3]
    _ = Nat.card (C.parts j ⊓ F : Subgroup G) * sz C F j * (c * loc C F j) := by
        rw [← h2, hc]; ring

end Covering

theorem coe_div_nat (N n : ℕ) (hn : n ≠ 0) :
    ((((N : ℝ≥0) / n : ℝ≥0)) : ℝ≥0∞) = (N : ℝ≥0∞) / n := by
  rw [ENNReal.coe_div (by exact_mod_cast hn)]
  simp

/-! ### Exponent data of a covering

The bridge from a covering to exponent vectors, shared by the general step-4
closure (`Step4Closure.false_of_covering`) and the `p = 7` closure below.
Fix primes `q : ι → ℕ` covering the prime divisors of `|G|`.  Per part `j`:
* `vec_head_add_vec_loc`: `v(dⱼ) = v(hⱼ) + v(ℓⱼ)`, from `dⱼ = hⱼℓⱼ`;
* `w_vec_head_add_vec_loc`: its weight is `1/dⱼ`;
* `injOn_vec_head_add_vec_loc`: distinct indices give distinct vectors;
* `W_up_heads_family_le`, `W_up_heads_nonUniv_le`: Lemma O on the heads,
  `W(up{v(hⱼ)}) ≤ Π·|⋃ shadows|/[G:F] ≤ Π·ν`. -/

section ExponentData

variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]
  {ι : Type*} {q : ι → ℕ}

/-- **`v(dⱼ) = v(hⱼ) + v(ℓⱼ)`**: the index vector splits into head and local
parts. -/
theorem vec_head_add_vec_loc (hsm : Smooth q (Nat.card G)) (j : κ) :
    vec q (head C F j) + vec q (loc C F j) = vec q ((C.parts j).index) := by
  have hsmh : Smooth q (head C F j) :=
    (hsm.of_dvd F.index_dvd_card).of_dvd (head_dvd_index C F j)
  have hsml : Smooth q (loc C F j) := hsm.of_dvd (loc_dvd_card C F j)
  rw [index_eq_head_mul_loc C F j, vec_mul hsmh.1 hsml.1]

variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi

/-- The weight of `v(hⱼ) + v(ℓⱼ)` is `1/[G : Hⱼ]`. -/
theorem w_vec_head_add_vec_loc [Fintype ι] (hsm : Smooth q (Nat.card G)) (j : κ) :
    w (ratio q) (vec q (head C F j) + vec q (loc C F j)) =
      ((((C.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [vec_head_add_vec_loc C F hsm j, w_vec hq hqi (hsm.of_dvd (C.parts j).index_dvd_card)]

/-- Parts with distinct indices have distinct vectors `v(hⱼ) + v(ℓⱼ)`. -/
theorem injOn_vec_head_add_vec_loc [Finite ι] (hsm : Smooth q (Nat.card G)) {J : Set κ}
    (hdist : Set.InjOn (fun j ↦ (C.parts j).index) J) :
    Set.InjOn (fun j ↦ vec q (head C F j) + vec q (loc C F j)) J := by
  intro a ha b hb h
  simp only [vec_head_add_vec_loc C F hsm] at h
  exact hdist ha hb (vec_injOn hq hqi (hsm.of_dvd (C.parts a).index_dvd_card)
    (hsm.of_dvd (C.parts b).index_dvd_card) h)

/-- **Lemma O on the heads of a family `T`**:
`W(up{v(hⱼ) : j ∈ T}) ≤ Π·|⋃_{j∈T} shadowⱼ|/[G:F]`. -/
theorem W_up_heads_family_le [Fintype ι] [Group.IsSolvable G] (hsm : Smooth q (Nat.card G))
    (T : Finset κ) :
    W (ratio q) (up (((T.image (head C F)).image (vec q) : Finset (ι → ℕ)) :
      Set (ι → ℕ))) ≤
        (PiN q : ℝ≥0∞) * (((((⋃ j ∈ T, shadow C F j).ncard : ℝ≥0) / F.index : ℝ≥0)) :
          ℝ≥0∞) := by
  classical
  have hH : ∀ h ∈ T.image (head C F), h ∣ F.index := by
    intro h hh
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hh
    exact head_dvd_index C F j
  have himg : (T.image (head C F)).image (F.index / ·) = T.image (sz C F) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun j _ ↦ index_div_head C F j
  have hμ := divisorMass_le_ncard_shadows C F T
  rw [← himg] at hμ
  refine (W_up_heads_le hq hqi (hsm.of_dvd F.index_dvd_card) _ hH hμ).trans (le_of_eq ?_)
  rw [coe_div_nat _ _ F.index_ne_zero_of_finite, mul_div_assoc]

/-- **Lemma O over the non-universal parts**: `W(U) ≤ Π·ν`, where `U` is the
up-set of their heads and `ν = ∑ 1/[G : Hⱼ]` over them.  A part meeting a
non-universal shadow is non-universal, so the fibre count stays inside. -/
theorem W_up_heads_nonUniv_le [Fintype ι] [Group.IsSolvable G]
    (hsm : Smooth q (Nat.card G)) :
    W (ratio q) (up ((((nonUniv C F).image (head C F)).image (vec q) : Finset (ι → ℕ)) :
      Set (ι → ℕ))) ≤
        (PiN q : ℝ≥0∞) * ((∑ j ∈ nonUniv C F, ((C.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  classical
  refine (W_up_heads_family_le C F hq hqi hsm _).trans ?_
  gcongr
  refine ncard_div_le C F _ _ (card_mul_ncard_le_of_meet C F _ _ fun k δ hδ hδk ↦ ?_)
  obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.mp hδ
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, not_le_of_meet C F (Finset.mem_filter.mp hj).2 hδj hδk⟩

end ExponentData


end SevenJoin
end Erdos274
end

/-!
# Sun's bound with a solvable quotient, and the product chain bound

The Sun bound, weight calculus and quotient-shadow machinery used here are Menon's (see the
file header). Below, Menon's Lemma O (`divisorMass_le_ncard_shadows`, `W_up_heads_family_le`,
`W_up_heads_nonUniv_le`) is restated with the weaker hypothesis that `G ⧸ F` is solvable; the
proofs are his, unchanged otherwise.

New here: the product chain bound `W_iUnion_shift_add` for any finite set of shifts.
-/

namespace ShellCore

open Erdos274 Erdos274.QuotientShadow Erdos274.SevenJoin Erdos274.ExpWeight
  Erdos274.ApexCharging Erdos274.DivisorWeight MulAction Set
open scoped ENNReal NNReal Pointwise

universe uG uK

/-- `Π_S = ∏_{p ∈ S} p/(p-1)`. -/
noncomputable def piFactor (S : Finset ℕ) : ℚ := ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)

/-- Shell constant `c(M) = 1 - ∏_{m ∈ M} (1 - 1/m)`. -/
noncomputable def shellConst (M : Finset ℕ) : ℚ := 1 - ∏ m ∈ M, (1 - (m : ℚ)⁻¹)

/-! ### Sun's bound (Menon's Lemma O) with only `G ⧸ F` solvable -/

section SunQuotient

variable {G : Type uG} [Group G] [Fintype G] {κ : Type uK} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]

/-- Adapted from Menon `QuotientShadow.divisorMass_le_ncard_shadows`
(Jostamon/erdos274-hs-solvable, Apache-2.0): hypothesis `[IsSolvable (G ⧸ F)]` instead of
`[IsSolvable G]`. -/
theorem sun_bound [Group.IsSolvable (G ⧸ F)] (T : Finset κ) :
    divisorMass (T.image (sz C F)) ≤ (⋃ j ∈ T, shadow C F j).ncard := by
  classical
  let κ' := {j // j ∈ T}
  let K : κ' → Subgroup (G ⧸ F) := fun i ↦ shK C F i.1
  let ω : κ' → G ⧸ F := fun i ↦ ((C.reps i.1 : G) : G ⧸ F)
  have hO := mass_le_ncard_iUnion_orbit (H := (⊤ : Subgroup (G ⧸ F)))
    (Subgroup.PrimeNormalChain.of_isSolvable (G ⧸ F)) κ' ω K (fun _ ↦ le_top)
    (fun i x _ ↦ by
      have hst : stabilizer (G ⧸ F) x = ⊥ := by
        ext k
        simp
      rw [top_inf_eq, hst, Subgroup.card_bot]
      exact Nat.coprime_one_right _)
  have hD : divisorClosure (T.image (sz C F)) ⊆
      Finset.univ.biUnion fun i : κ' ↦ ((orbit (K i) (ω i)).ncard).divisors := by
    intro d hd
    obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, ?_⟩
    change d ∈ ((orbit (shK C F j) ((C.reps j : G) : G ⧸ F)).ncard).divisors
    rw [orbit_shK]
    exact hdt
  have hU : (⋃ i, orbit (K i) (ω i)) ⊆ ⋃ j ∈ T, shadow C F j := by
    intro δ hδ
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hδ
    change δ ∈ orbit (shK C F i.1) ((C.reps i.1 : G) : G ⧸ F) at hi
    rw [orbit_shK] at hi
    exact Set.mem_iUnion₂.mpr ⟨i.1, i.2, hi⟩
  exact (mass_mono hD).trans (hO.trans (Set.ncard_le_ncard hU))

variable {ι : Type*} {q : ι → ℕ} (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi

/-- Adapted from Menon `SevenJoin.W_up_heads_family_le` (Apache-2.0), solvable quotient only. -/
theorem W_up_heads_family_le' [Fintype ι] [Group.IsSolvable (G ⧸ F)]
    (hsm : Smooth q (Nat.card G)) (T : Finset κ) :
    W (ratio q) (up (((T.image (head C F)).image (vec q) : Finset (ι → ℕ)) :
      Set (ι → ℕ))) ≤
        (PiN q : ℝ≥0∞) * (((((⋃ j ∈ T, shadow C F j).ncard : ℝ≥0) / F.index : ℝ≥0)) :
          ℝ≥0∞) := by
  classical
  have hH : ∀ h ∈ T.image (head C F), h ∣ F.index := by
    intro h hh
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hh
    exact head_dvd_index C F j
  have himg : (T.image (head C F)).image (F.index / ·) = T.image (sz C F) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun j _ ↦ index_div_head C F j
  have hμ := sun_bound C F T
  rw [← himg] at hμ
  refine (W_up_heads_le hq hqi (hsm.of_dvd F.index_dvd_card) _ hH hμ).trans (le_of_eq ?_)
  rw [coe_div_nat _ _ F.index_ne_zero_of_finite, mul_div_assoc]

/-- Adapted from Menon `SevenJoin.W_up_heads_nonUniv_le` (Apache-2.0): `W(U) ≤ Π·ν` with only
`G ⧸ F` solvable. -/
theorem W_up_heads_nonUniv_le' [Fintype ι] [Group.IsSolvable (G ⧸ F)]
    (hsm : Smooth q (Nat.card G)) :
    W (ratio q) (up ((((nonUniv C F).image (head C F)).image (vec q) : Finset (ι → ℕ)) :
      Set (ι → ℕ))) ≤
        (PiN q : ℝ≥0∞) * ((∑ j ∈ nonUniv C F, ((C.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  classical
  refine (W_up_heads_family_le' C F hq hqi hsm _).trans ?_
  gcongr
  refine ncard_div_le C F _ _ (card_mul_ncard_le_of_meet C F _ _ fun k δ hδ hδk ↦ ?_)
  obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.mp hδ
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, not_le_of_meet C F (Finset.mem_filter.mp hj).2 hδj hδk⟩

end SunQuotient

/-! ### The product chain bound for shifts of an up-set (new) -/

section Chain

variable {ι : Type*} [Fintype ι] {α : Type*}

omit [Fintype ι] in
/-- A shift of an up-set lies in the up-set. -/
theorem shift_up_subset (H : Set (ι → ℕ)) (e : ι → ℕ) : shift e (up H) ⊆ up H := by
  intro z hz
  obtain ⟨h, hh, hle⟩ := mem_shift_up.1 hz
  exact ⟨h, hh, le_trans le_self_add hle⟩

omit [Fintype ι] in
/-- The key step: points of `U + e` outside `X = ⋃ (U + eₐ)` come from points of `U` outside `X`. -/
theorem inter_shift_subset (H : Set (ι → ℕ)) (s : Finset α) (e : α → ι → ℕ) (a : ι → ℕ) :
    (up H \ ⋃ b ∈ s, shift (e b) (up H)) ∩ shift a (up H) ⊆
      shift a (up H \ ⋃ b ∈ s, shift (e b) (up H)) := by
  rintro z ⟨⟨_, hzX⟩, hz⟩
  obtain ⟨u, hu, rfl⟩ := hz
  refine ⟨u, ⟨hu, ?_⟩, rfl⟩
  intro huX
  apply hzX
  obtain ⟨b, hb, hub⟩ := Set.mem_iUnion₂.1 huX
  refine Set.mem_iUnion₂.2 ⟨b, hb, ?_⟩
  obtain ⟨h, hh, hle⟩ := mem_shift_up.1 hub
  exact mem_shift_up.2 ⟨h, hh, le_trans hle le_self_add⟩

/-- **Product chain bound** (Menon Remark 6.4, for arbitrary shifts):
`W(U \ ⋃_{a ∈ s} (U + eₐ)) ≥ ∏_{a ∈ s} (1 - w(eₐ)) · W(U)`. -/
theorem prod_mul_le_W_sdiff (r : ι → ℝ≥0∞) (H : Set (ι → ℕ)) (e : α → ι → ℕ)
    (hw : ∀ a, w r (e a) ≤ 1) (hfin : W r (up H) ≠ ⊤) (s : Finset α) :
    (∏ a ∈ s, (1 - w r (e a))) * W r (up H) ≤ W r (up H \ ⋃ b ∈ s, shift (e b) (up H)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    set X := ⋃ b ∈ s, shift (e b) (up H) with hX
    set A := W r (up H \ X) with hA
    have hAfin : A ≠ ⊤ := ne_top_of_le_ne_top hfin (W_mono diff_subset)
    have hsplit : A = W r (up H \ ⋃ b ∈ insert a s, shift (e b) (up H)) +
        W r ((up H \ X) ∩ shift (e a) (up H)) := by
      have hset : up H \ ⋃ b ∈ insert a s, shift (e b) (up H) =
          (up H \ X) \ shift (e a) (up H) := by
        rw [Finset.set_biUnion_insert, hX]
        ext z
        simp only [mem_diff, mem_union, not_or]
        tauto
      rw [hset, hA, ← W_union_of_disjoint (disjoint_sdiff_left.mono_right inter_subset_right)]
      congr 1
      ext z
      simp only [mem_union, mem_diff, mem_inter_iff]
      tauto
    have hint : W r ((up H \ X) ∩ shift (e a) (up H)) ≤ w r (e a) * A := by
      rw [hA, ← W_shift]
      exact W_mono (inter_shift_subset H s e (e a))
    have hkey : (1 - w r (e a)) * A + w r (e a) * A ≤
        W r (up H \ ⋃ b ∈ insert a s, shift (e b) (up H)) + w r (e a) * A := by
      rw [← add_mul, tsub_add_cancel_of_le (hw a), one_mul]
      calc A = _ := hsplit
        _ ≤ _ := add_le_add le_rfl hint
    have hwA : w r (e a) * A ≠ ⊤ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hw a)) hAfin
    have hstep := (ENNReal.add_le_add_iff_right hwA).1 hkey
    rw [Finset.prod_insert has, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih zero_le).trans hstep

/-- The union of the shifts has weight at most `(1 - ∏ (1 - w(eₐ))) · W(U)`, in additive form. -/
theorem W_iUnion_shift_add (r : ι → ℝ≥0∞) (H : Set (ι → ℕ)) (e : α → ι → ℕ)
    (hw : ∀ a, w r (e a) ≤ 1) (hfin : W r (up H) ≠ ⊤) (s : Finset α) :
    W r (⋃ b ∈ s, shift (e b) (up H)) + (∏ a ∈ s, (1 - w r (e a))) * W r (up H) ≤
      W r (up H) := by
  have hsub : (⋃ b ∈ s, shift (e b) (up H)) ⊆ up H :=
    Set.iUnion₂_subset fun b _ ↦ shift_up_subset H (e b)
  calc _ ≤ W r (⋃ b ∈ s, shift (e b) (up H)) +
        W r (up H \ ⋃ b ∈ s, shift (e b) (up H)) :=
        add_le_add le_rfl (prod_mul_le_W_sdiff r H e hw hfin s)
    _ = W r (up H) := by
        rw [← W_union_of_disjoint disjoint_sdiff_right, union_diff_cancel hsub]

end Chain

end ShellCore


/-!
# Theorem 6: the {2,3,5} shell theorem

Let `F ⊴ G` with `G ⧸ F` solvable. Suppose every subgroup `H` not containing `F` has local index
`[F : H ⊓ F]` equal to 5 or divisible by 6, 10 or 15, and suppose `|G|` has no prime factor
other than 2, 3, 5. Then every coset partition of `G` with pairwise distinct indices has
`F ≤ H_i` for every part.

It uses Menon's `Erdos274.Group.ExactCovering`, which is field for field the upstream
formal-conjectures structure. New here: the weight lemmas over `ℕ^{2,3,5}` (`peel23`,
`W_sh_diff`, `shellK`), fibre separation, and the assembly `k235`.
-/

open scoped ENNReal NNReal Pointwise

namespace K235

open Erdos274

/-! ### Weights on exponent vectors over the primes 2, 3, 5 (coordinates 0, 1, 2) -/

/-- `w(a) = 2^{-a₀} 3^{-a₁} 5^{-a₂}`. -/
noncomputable def wt (a : Fin 3 → ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ a 0 * 3 ^ a 1 * 5 ^ a 2)⁻¹

/-- `W(E) = Σ_{a ∈ E} w(a)`. -/
noncomputable def W (E : Set (Fin 3 → ℕ)) : ℝ≥0∞ := ∑' a, E.indicator wt a

/-- `E + b`. -/
def sh (b : Fin 3 → ℕ) (E : Set (Fin 3 → ℕ)) : Set (Fin 3 → ℕ) := (· + b) '' E

def e2 : Fin 3 → ℕ := ![1, 0, 0]
def e3 : Fin 3 → ℕ := ![0, 1, 0]
def v5 : Fin 3 → ℕ := ![0, 0, 1]
def v6 : Fin 3 → ℕ := ![1, 1, 0]
def v10 : Fin 3 → ℕ := ![1, 0, 1]
def v15 : Fin 3 → ℕ := ![0, 1, 1]

/-! ### Bridge to Menon's `ExpWeight` with the primes `q = (2, 3, 5)` -/

/-- The primes 2, 3, 5. -/
def q : Fin 3 → ℕ := ![2, 3, 5]

theorem q_prime : ∀ i, (q i).Prime := by
  intro i
  fin_cases i
  exacts [Nat.prime_two, Nat.prime_three, Nat.prime_five]

theorem q_inj : Function.Injective q := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [q]

theorem wt_eq : wt = ExpWeight.w (DivisorWeight.ratio q) := by
  funext a
  rw [DivisorWeight.w_ratio,
    ENNReal.coe_inv (by exact_mod_cast (DivisorWeight.prod_pow_ne_zero q_prime a))]
  simp [wt, q, Fin.prod_univ_three]

theorem W_eq (E : Set (Fin 3 → ℕ)) : W E = ExpWeight.W (DivisorWeight.ratio q) E := by
  rw [W, ExpWeight.W, wt_eq]

theorem sh_eq (b : Fin 3 → ℕ) (E : Set (Fin 3 → ℕ)) : sh b E = ExpWeight.shift b E := rfl

theorem PiN_q : (DivisorWeight.PiN q : ℝ) = 15 / 4 := by
  rw [DivisorWeight.PiN, NNReal.coe_prod, Fin.prod_univ_three]
  simp only [NNReal.coe_inv, DivisorWeight.coe_one_sub_ratioN q_prime]
  simp only [q, Fin.isValue, Matrix.cons_val_zero, Nat.cast_ofNat, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

theorem W_ne_top (E : Set (Fin 3 → ℕ)) : W E ≠ ⊤ := by
  rw [W_eq]
  refine ne_top_of_le_ne_top ?_ (ExpWeight.W_mono (Set.subset_univ E))
  rw [DivisorWeight.W_univ_ratio q_prime]
  exact ENNReal.coe_ne_top

theorem wt_le_one (a : Fin 3 → ℕ) : wt a ≤ 1 := by
  rw [wt, ENNReal.inv_le_one]
  exact one_le_mul (one_le_mul (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (by norm_num))

theorem wt_add (a b : Fin 3 → ℕ) : wt (a + b) = wt a * wt b := by
  rw [wt_eq]
  exact ExpWeight.w_add _ a b

theorem W_sh (b : Fin 3 → ℕ) (E : Set (Fin 3 → ℕ)) : W (sh b E) = wt b * W E := by
  rw [W_eq, W_eq, wt_eq, sh_eq]
  exact ExpWeight.W_shift b E

theorem sh_sh (a b : Fin 3 → ℕ) (E : Set (Fin 3 → ℕ)) : sh a (sh b E) = sh (b + a) E := by
  simp only [sh, Set.image_image, add_assoc]

/-- Lemma 1 (two-direction peel) for the primes 2 and 3. -/
theorem peel23 (U : Set (Fin 3 → ℕ)) (hU : IsUpperSet U) :
    W (sh e2 U ∪ sh e3 U) ≤ 2 / 3 * W U := by
  have h23 : e2 ≠ e3 := by
    intro h
    have := congr_fun h 0
    simp [e2, e3] at this
  have h := ShellCore.W_iUnion_shift_add (DivisorWeight.ratio q) U id
    (fun a ↦ wt_eq ▸ wt_le_one a) (by rw [← W_eq]; exact W_ne_top _) {e2, e3}
  simp only [ApexCharging.up, hU.upperClosure, Finset.set_biUnion_insert,
    Finset.set_biUnion_singleton, Finset.prod_pair h23, id, ← wt_eq, ← W_eq, ← sh_eq] at h
  have he2 : wt e2 = 2⁻¹ := by simp [wt, e2]
  have he3 : wt e3 = 3⁻¹ := by simp [wt, e3]
  rw [he2, he3] at h
  have hY := W_ne_top U
  have hX := W_ne_top (sh e2 U ∪ sh e3 U)
  rw [← ENNReal.toReal_le_toReal hX (by finiteness)]
  have h' := ENNReal.toReal_mono hY h
  rw [ENNReal.toReal_add hX (by finiteness)] at h'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat] at h' ⊢
  rw [ENNReal.toReal_sub_of_le (by norm_num) (by norm_num),
    ENNReal.toReal_sub_of_le (by norm_num) (by norm_num)] at h'
  simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h'
  linarith

/-- Lemma 2 (shift difference). -/
theorem W_sh_diff (E : Set (Fin 3 → ℕ)) (hE : IsUpperSet E) (a b : Fin 3 → ℕ) :
    W (sh a E \ sh (a + b) E) = wt a * (1 - wt b) * W E := by
  have hsub : sh (a + b) E ⊆ sh a E := by
    rintro z ⟨y, hy, rfl⟩
    exact ⟨y + b, hE le_self_add hy, show y + b + a = y + (a + b) by abel⟩
  have hsplit : W (sh a E) = W (sh a E \ sh (a + b) E) + W (sh (a + b) E) := by
    rw [W_eq, W_eq, W_eq, ← ExpWeight.W_union_of_disjoint Set.disjoint_sdiff_left,
      Set.sdiff_union_of_subset hsub]
  rw [W_sh, W_sh, wt_add] at hsplit
  have ha : wt a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (wt_le_one a)
  have hb : wt b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (wt_le_one b)
  have hE' := W_ne_top E
  refine (ENNReal.add_left_inj (a := wt a * wt b * W E) (by finiteness)).1 ?_
  rw [← hsplit, ← add_mul, ← mul_add, tsub_add_cancel_of_le (wt_le_one b), mul_one]

/-- Lemma 3 (combined shell bound). -/
theorem shellK (U A B : Set (Fin 3 → ℕ)) (hU : IsUpperSet U) (hA : IsUpperSet A)
    (hB : IsUpperSet B) (hAU : A ⊆ U) (hBU : B ⊆ U) :
    W (sh v5 A ∪ sh v6 B ∪ sh v10 U ∪ sh v15 U) ≤ 2 / 15 * W U + 1 / 10 * W A + 2 / 15 * W B := by
  have e10 : e2 + v5 = v10 := by
    funext i
    fin_cases i <;> rfl
  have e15 : e3 + v5 = v15 := by
    funext i
    fin_cases i <;> rfl
  have e65 : v6 + v5 = e3 + v10 := by
    funext i
    fin_cases i <;> rfl
  have e52 : v5 + e2 = v10 := by
    funext i
    fin_cases i <;> rfl
  have hC : sh v10 U ∪ sh v15 U = sh v5 (sh e2 U ∪ sh e3 U) := by
    rw [show sh v5 (sh e2 U ∪ sh e3 U) = sh v5 (sh e2 U) ∪ sh v5 (sh e3 U) from
      Set.image_union _ _ _, sh_sh, sh_sh, e10, e15]
  have hsub10 : ∀ {D : Set (Fin 3 → ℕ)}, D ⊆ U → sh v10 D ⊆ sh v10 U :=
    fun hD ↦ Set.image_mono hD
  have hsubK : sh v5 A ∪ sh v6 B ∪ sh v10 U ∪ sh v15 U ⊆
      (sh v10 U ∪ sh v15 U) ∪ (sh v5 A \ sh (v5 + e2) A) ∪ (sh v6 B \ sh (v6 + v5) B) := by
    rintro z (((hz | hz) | hz) | hz)
    · by_cases hz' : z ∈ sh (v5 + e2) A
      · rw [e52] at hz'
        exact Or.inl (Or.inl (Or.inl (hsub10 hAU hz')))
      · exact Or.inl (Or.inr ⟨hz, hz'⟩)
    · by_cases hz' : z ∈ sh (v6 + v5) B
      · obtain ⟨y, hy, rfl⟩ := hz'
        refine Or.inl (Or.inl (Or.inl ⟨y + e3, hBU (hB le_self_add hy), ?_⟩))
        change y + e3 + v10 = y + (v6 + v5)
        rw [e65, add_assoc]
      · exact Or.inr ⟨hz, hz'⟩
    · exact Or.inl (Or.inl (Or.inl hz))
    · exact Or.inl (Or.inl (Or.inr hz))
  have hWU : ∀ S T : Set (Fin 3 → ℕ), W (S ∪ T) ≤ W S + W T := fun S T ↦ by
    simp only [W_eq]
    exact ExpWeight.W_union_le S T
  have hWmono : ∀ {S T : Set (Fin 3 → ℕ)}, S ⊆ T → W S ≤ W T := fun h ↦ by
    simp only [W_eq]
    exact ExpWeight.W_mono h
  have h1 := peel23 U hU
  have hw5 : wt v5 = 5⁻¹ := by simp [wt, v5]
  have hw2 : wt e2 = 2⁻¹ := by simp [wt, e2]
  have hw6 : wt v6 = 6⁻¹ := by
    simp only [wt, v6, Fin.isValue, Matrix.cons_val_zero, pow_one, Matrix.cons_val_one,
      Matrix.cons_val, pow_zero, mul_one, inv_inj]
    norm_num
  have hfU := W_ne_top U
  have hfA := W_ne_top A
  have hfB := W_ne_top B
  calc W (sh v5 A ∪ sh v6 B ∪ sh v10 U ∪ sh v15 U)
      ≤ W (sh v10 U ∪ sh v15 U) + W (sh v5 A \ sh (v5 + e2) A) +
          W (sh v6 B \ sh (v6 + v5) B) :=
        (hWmono hsubK).trans ((hWU _ _).trans (add_le_add_left (hWU _ _) _))
    _ ≤ 5⁻¹ * (2 / 3 * W U) + 5⁻¹ * (1 - 2⁻¹) * W A + 6⁻¹ * (1 - 5⁻¹) * W B := by
        rw [hC, W_sh, W_sh_diff A hA, W_sh_diff B hB, hw5, hw2, hw6]
        gcongr
    _ = 2 / 15 * W U + 1 / 10 * W A + 2 / 15 * W B := by
        rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
        rw [ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness)]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat,
          ENNReal.toReal_inv, ENNReal.toReal_one]
        rw [ENNReal.toReal_sub_of_le (by norm_num) (by norm_num),
          ENNReal.toReal_sub_of_le (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
        ring

/-! ### Group side -/

/-- Condition (*) on a local index: 5, or divisible by 6, 10 or 15. -/
def ClassOK (n : ℕ) : Prop := n = 5 ∨ 6 ∣ n ∨ 10 ∣ n ∨ 15 ∣ n

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]

/-- The image in `G ⧸ F` of the `i`-th coset (the set `X_i`). -/
def img (F : Subgroup G) [F.Normal] (P : Group.ExactCovering G ι) (i : ι) : Set (G ⧸ F) :=
  (QuotientGroup.mk : G → G ⧸ F) '' (P.reps i • (P.parts i : Set G))

/-- Lemma 5 (fibre separation): a part of local index 5 and a part of local index prime to 5
meet no common `F`-coset. -/
theorem fibre_separation [Finite G] (F : Subgroup G) [F.Normal] (P : Group.ExactCovering G ι)
    {i j : ι} (hij : i ≠ j) (hi : (P.parts i).relIndex F = 5)
    (hj : Nat.Coprime 5 ((P.parts j).relIndex F)) :
    Disjoint (img F P i) (img F P j) := by
  set Hi := P.parts i with hHi
  set Hj := P.parts j with hHj
  -- `[Hj ⊓ F : Hi ⊓ Hj ⊓ F] = 5`
  have e1 := Subgroup.relIndex_inf_mul_relIndex Hi Hj F
  have e2 := Subgroup.relIndex_inf_mul_relIndex Hj Hi F
  rw [inf_comm Hj Hi, hi] at e2
  have hdvd : 5 ∣ Hi.relIndex (Hj ⊓ F) := by
    have h : 5 ∣ Hi.relIndex (Hj ⊓ F) * Hj.relIndex F :=
      ⟨Hj.relIndex (Hi ⊓ F), by rw [e1, ← e2, mul_comm]⟩
    exact hj.dvd_of_dvd_mul_right h
  have hle : Hi.relIndex (Hj ⊓ F) ≤ 5 :=
    hi ▸ Subgroup.relIndex_le_of_le_right inf_le_right (by rw [hi]; norm_num)
  have hpos : Hi.relIndex (Hj ⊓ F) ≠ 0 :=
    Subgroup.index_ne_zero_of_finite (H := Hi.subgroupOf (Hj ⊓ F))
  have h5 : Hi.relIndex (Hj ⊓ F) = 5 :=
    le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd)
  -- so `Hj ⊓ F` acts transitively on `F ⧸ (Hi ⊓ F)`
  let emb := Subgroup.quotientSubgroupOfEmbeddingOfLE Hi (inf_le_right : Hj ⊓ F ≤ F)
  have hbij : Function.Bijective emb := emb.injective.bijective_of_nat_card_le (by
    change Hi.relIndex F ≤ Hi.relIndex (Hj ⊓ F)
    rw [hi, h5])
  rw [Set.disjoint_left]
  rintro δ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.1 hx
  obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.1 hy
  have hf : (P.reps j • b)⁻¹ * (P.reps i • a) ∈ F := QuotientGroup.eq.1 hxy
  obtain ⟨z, hz⟩ := hbij.2 (((⟨_, hf⟩ : F)) : F ⧸ Hi.subgroupOf F)
  induction z using QuotientGroup.induction_on with
  | H c =>
  rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq,
    Subgroup.mem_subgroupOf] at hz
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion] at hz
  have hcj : (c : G) ∈ Hj := c.2.1
  have hdis : Disjoint (P.reps i • (Hi : Set G)) (P.reps j • (Hj : Set G)) :=
    P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij
  refine Set.disjoint_left.1 hdis (?_ : P.reps j • b * (c : G) ∈ P.reps i • (Hi : Set G)) ?_
  · refine Set.mem_smul_set.2 ⟨a * ((c : G)⁻¹ * ((P.reps j • b)⁻¹ * (P.reps i • a)))⁻¹,
      Hi.mul_mem ha (Hi.inv_mem hz), ?_⟩
    simp only [smul_eq_mul]
    group
  · refine Set.mem_smul_set.2 ⟨b * c, Hj.mul_mem hb hcj, ?_⟩
    simp only [smul_eq_mul, mul_assoc]

/-- Menon's shadow of a part is its image `img`. -/
theorem shadow_eq_img [Fintype G] (F : Subgroup G) [F.Normal] (P : Group.ExactCovering G ι)
    (j : ι) : QuotientShadow.shadow P F j = img F P j := by
  ext δ
  rw [QuotientShadow.mem_shadow_iff]
  constructor
  · rintro ⟨h, hh, hδ⟩
    exact ⟨P.reps j * h, Set.mem_smul_set.2 ⟨h, hh, rfl⟩, hδ⟩
  · rintro ⟨x, hx, hδ⟩
    obtain ⟨h, hh, rfl⟩ := Set.mem_smul_set.1 hx
    exact ⟨h, hh, hδ⟩

/-- **Theorem 6.** -/
theorem k235 (G : Type) [Group G] [Fintype G] (F : Subgroup G) [F.Normal]
    (hQ : Group.IsSolvable (G ⧸ F))
    (hF : ∀ H : Subgroup G, ¬ F ≤ H → ClassOK (H.relIndex F))
    (h235 : (Nat.card G).primeFactors ⊆ {2, 3, 5})
    {κ : Type} [Fintype κ] (P : Group.ExactCovering G κ)
    (hdist : ∀ i j, i ≠ j → (P.parts i).index ≠ (P.parts j).index) :
    ∀ i, F ≤ P.parts i := by
  classical
  have := hQ
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  set J := QuotientShadow.nonUniv P F with hJdef
  have hmemJ : ∀ j, j ∈ J ↔ ¬ F ≤ P.parts j := fun j ↦ by simp [hJdef, QuotientShadow.nonUniv]
  have hi0J : i0 ∈ J := (hmemJ i0).2 hi0
  set n := Nat.card G with hndef
  have hsm : DivisorWeight.Smooth q n := by
    refine ⟨Nat.card_pos.ne', fun p hp ↦ ?_⟩
    have h := h235 hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  set r := DivisorWeight.ratio q with hr
  set loc : κ → ℕ := SevenJoin.loc P F with hloc
  set hd : κ → Fin 3 → ℕ := fun j ↦ DivisorWeight.vec q (SevenJoin.head P F j) with hhd
  set l : κ → Fin 3 → ℕ := fun j ↦ DivisorWeight.vec q (loc j) with hl
  set JA := J.filter (fun j ↦ loc j = 5) with hJA
  set JB := J.filter (fun j ↦ 6 ∣ loc j ∧ ¬ 5 ∣ loc j) with hJB
  set U : Set (Fin 3 → ℕ) := ApexCharging.up ((J.image hd : Finset _) : Set (Fin 3 → ℕ)) with hU
  set A : Set (Fin 3 → ℕ) := ApexCharging.up ((JA.image hd : Finset _) : Set (Fin 3 → ℕ))
    with hA
  set B : Set (Fin 3 → ℕ) := ApexCharging.up ((JB.image hd : Finset _) : Set (Fin 3 → ℕ))
    with hB
  set K := sh v5 A ∪ sh v6 B ∪ sh v10 U ∪ sh v15 U with hK
  -- exponent vectors of 5, 6, 10, 15
  have hvec : ∀ (m : ℕ) (v : Fin 3 → ℕ), ∏ i, q i ^ v i = m → DivisorWeight.vec q m = v :=
    fun m v h ↦ h ▸ DivisorWeight.vec_prod_pow q_prime q_inj v
  have h5 : DivisorWeight.vec q 5 = v5 := hvec 5 v5 (by simp [Fin.prod_univ_three, q, v5])
  have h6 : DivisorWeight.vec q 6 = v6 := hvec 6 v6 (by simp [Fin.prod_univ_three, q, v6])
  have h10 : DivisorWeight.vec q 10 = v10 := hvec 10 v10 (by simp [Fin.prod_univ_three, q, v10])
  have h15 : DivisorWeight.vec q 15 = v15 := hvec 15 v15 (by simp [Fin.prod_univ_three, q, v15])
  have hsmm : ∀ m, m ∣ n → DivisorWeight.Smooth q m := fun m hm ↦ hsm.of_dvd hm
  have hlocn : ∀ j, loc j ∣ n := fun j ↦ SevenJoin.loc_dvd_card P F j
  have hloc0 : ∀ j, loc j ≠ 0 := fun j ↦ ((hsmm _ (hlocn j))).1
  have hle : ∀ (m : ℕ) (j : κ), m ∣ loc j → DivisorWeight.vec q m ≤ l j := fun m j hmj ↦
    (DivisorWeight.vec_le_iff (hsmm m (hmj.trans (hlocn j))) (hloc0 j)).2 hmj
  -- Step 1: every index vector lies in `K`
  have hmemU : ∀ j ∈ J, hd j ∈ U := fun j hj ↦
    ApexCharging.mem_up_of_mem (Finset.mem_coe.2 (Finset.mem_image_of_mem hd hj))
  have hstep1 : ∀ j ∈ J, hd j + l j ∈ K := by
    intro j hj
    have hU10 : 10 ∣ loc j → hd j + l j ∈ K := fun h ↦ Or.inl (Or.inr (by
      rw [sh_eq]
      exact ApexCharging.add_mem_shift_up (hmemU j hj) (h10 ▸ hle 10 j h)))
    rcases hF _ ((hmemJ j).1 hj) with h | h | h | h
    · have hjA : j ∈ JA := Finset.mem_filter.2 ⟨hj, h⟩
      refine Or.inl (Or.inl (Or.inl ?_))
      rw [sh_eq]
      exact ApexCharging.add_mem_shift_up
        (ApexCharging.mem_up_of_mem (Finset.mem_coe.2 (Finset.mem_image_of_mem hd hjA)))
        (h5 ▸ hle 5 j (dvd_of_eq h.symm))
    · by_cases h5j : 5 ∣ loc j
      · exact hU10 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
          ((show 2 ∣ 6 by norm_num).trans h) h5j)
      · have hjB : j ∈ JB := Finset.mem_filter.2 ⟨hj, h, h5j⟩
        refine Or.inl (Or.inl (Or.inr ?_))
        rw [sh_eq]
        exact ApexCharging.add_mem_shift_up
          (ApexCharging.mem_up_of_mem (Finset.mem_coe.2 (Finset.mem_image_of_mem hd hjB)))
          (h6 ▸ hle 6 j h)
    · exact hU10 h
    · refine Or.inr ?_
      rw [sh_eq]
      exact ApexCharging.add_mem_shift_up (hmemU j hj) (h15 ▸ hle 15 j h)
  -- Step 2: strictness, `ν + w(x) ≤ W(K)` for one extra point `x ∈ K`
  have hdist' : Set.InjOn (fun j ↦ (P.parts j).index) (J : Set κ) := fun a _ b _ hab ↦ by
    by_contra h
    exact hdist a b h hab
  have hinj : Set.InjOn (fun j ↦ hd j + l j) (J : Set κ) :=
    SevenJoin.injOn_vec_head_add_vec_loc P F q_prime q_inj hsm hdist'
  have hwd : ∀ j, ExpWeight.w r (hd j + l j) = ((((P.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    SevenJoin.w_vec_head_add_vec_loc P F q_prime q_inj hsm
  set νN : ℝ≥0 := ∑ j ∈ J, ((P.parts j).index : ℝ≥0)⁻¹ with hνN
  have hνsum : ∑ j ∈ J, ExpWeight.w r (hd j + l j) = (νN : ℝ≥0∞) := by
    rw [hνN, ENNReal.ofNNReal_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ hwd j
  set M := J.sup (fun j ↦ (hd j + l j) 0) + 1 with hM
  set x : Fin 3 → ℕ := hd i0 + v10 + ![M, 0, 0] with hx
  have hxK : x ∈ K := by
    refine Or.inl (Or.inr ?_)
    rw [sh_eq, ApexCharging.mem_shift_up]
    refine ⟨hd i0, Finset.mem_coe.2 (Finset.mem_image_of_mem hd hi0J), ?_⟩
    rw [hx]
    exact le_self_add
  have hxV : ∀ j ∈ J, x ≠ hd j + l j := by
    intro j hj hxj
    have h1 : (hd j + l j) 0 < M := Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ (hd j + l j) 0) hj)
    have h2 : M ≤ x 0 := by simp [hx]
    rw [hxj] at h2
    omega
  have hstrict : (νN : ℝ≥0∞) + ExpWeight.w r x ≤ W K := by
    rw [← hνsum, W_eq]
    exact ExpWeight.sum_add_weight_le_W_of_injOn J _ hinj x K hxK hxV hstep1
  have hwx : ExpWeight.w r x ≠ 0 := ExpWeight.w_ne_zero (DivisorWeight.ratio_ne_zero q_prime) x
  -- Step 4: Sun's bound in `G ⧸ F`
  have himg : ∀ T : Finset κ, (T.image (SevenJoin.head P F)).image (DivisorWeight.vec q) =
      T.image hd := fun T ↦ by
    rw [Finset.image_image]
    rfl
  have hSunU : W U ≤ (DivisorWeight.PiN q : ℝ≥0∞) * νN := by
    rw [W_eq, hU, ← himg]
    exact ShellCore.W_up_heads_nonUniv_le' P F q_prime q_inj hsm
  set ΩA := ⋃ j ∈ JA, QuotientShadow.shadow P F j with hΩA
  set ΩB := ⋃ j ∈ JB, QuotientShadow.shadow P F j with hΩB
  have hSunA : W A ≤ (DivisorWeight.PiN q : ℝ≥0∞) *
      (((ΩA.ncard : ℝ≥0) / F.index : ℝ≥0) : ℝ≥0∞) := by
    rw [W_eq, hA, ← himg]
    exact ShellCore.W_up_heads_family_le' P F q_prime q_inj hsm JA
  have hSunB : W B ≤ (DivisorWeight.PiN q : ℝ≥0∞) *
      (((ΩB.ncard : ℝ≥0) / F.index : ℝ≥0) : ℝ≥0∞) := by
    rw [W_eq, hB, ← himg]
    exact ShellCore.W_up_heads_family_le' P F q_prime q_inj hsm JB
  -- Lemma 5: the A-fibres and B-fibres are disjoint
  have hdisj : Disjoint ΩA ΩB := by
    rw [Set.disjoint_left]
    intro δ hδA hδB
    obtain ⟨i, hi, hδi⟩ := Set.mem_iUnion₂.1 hδA
    obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.1 hδB
    have hi' := Finset.mem_filter.1 hi
    have hj' := Finset.mem_filter.1 hj
    have hij : i ≠ j := fun h ↦ hj'.2.2 (by rw [← h, hi'.2])
    have hcop : Nat.Coprime 5 (loc j) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hj'.2.2
    rw [shadow_eq_img] at hδi hδj
    exact Set.disjoint_left.1 (fibre_separation F P hij hi'.2 hcop) hδi hδj
  have hAB : ((ΩA.ncard : ℝ≥0) / F.index) + ((ΩB.ncard : ℝ≥0) / F.index) ≤ νN := by
    rw [← add_div, ← Nat.cast_add, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    refine SevenJoin.ncard_div_le P F _ _
      (SevenJoin.card_mul_ncard_le_of_meet P F _ _ fun k δ hδ hδk ↦ ?_)
    have hJAB : ∀ j ∈ JA ∪ JB, j ∈ J := fun j hj ↦ by
      rcases Finset.mem_union.1 hj with h | h
      exacts [(Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).1]
    obtain ⟨j, hj, hδj⟩ : ∃ j ∈ JA ∪ JB, δ ∈ QuotientShadow.shadow P F j := by
      rcases hδ with h | h
      · obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.1 h
        exact ⟨j, Finset.mem_union_left _ hj, hδj⟩
      · obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.1 h
        exact ⟨j, Finset.mem_union_right _ hj, hδj⟩
    exact (hmemJ k).2 (SevenJoin.not_le_of_meet P F ((hmemJ j).1 (hJAB j hj)) hδj hδk)
  -- Step 3: the shell bound
  have hsubU : ∀ T ⊆ J, ApexCharging.up ((T.image hd : Finset _) : Set (Fin 3 → ℕ)) ⊆ U :=
    fun T hT z ⟨g, hg, hgz⟩ ↦
      ⟨g, Finset.mem_coe.2 (Finset.image_subset_image hT (Finset.mem_coe.1 hg)), hgz⟩
  have hshell := shellK U A B (UpperSet.upper _) (UpperSet.upper _) (UpperSet.upper _)
    (hsubU JA (Finset.filter_subset _ _)) (hsubU JB (Finset.filter_subset _ _))
  -- Step 5: to the reals
  have hwxt : ExpWeight.w r x ≠ ⊤ := ExpWeight.w_ne_top (fun _ ↦ DivisorWeight.ratio_ne_top _) x
  have r1 := ENNReal.toReal_mono (W_ne_top K) hstrict
  rw [ENNReal.toReal_add ENNReal.coe_ne_top hwxt, ENNReal.coe_toReal] at r1
  have hfU := W_ne_top U
  have hfA := W_ne_top A
  have hfB := W_ne_top B
  have r2 := ENNReal.toReal_mono (by finiteness) hshell
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at r2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    at r2
  have r3 := ENNReal.toReal_mono (by finiteness) hSunU
  have r4 := ENNReal.toReal_mono (by finiteness) hSunA
  have r5 := ENNReal.toReal_mono (by finiteness) hSunB
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, PiN_q] at r3 r4 r5
  have r6 := NNReal.coe_le_coe.2 hAB
  push_cast at r6
  have r7 : 0 < (ExpWeight.w r x).toReal := ENNReal.toReal_pos hwx hwxt
  have hA0 : (0 : ℝ) ≤ ((ΩA.ncard : ℝ≥0) / F.index : ℝ≥0) := NNReal.coe_nonneg _
  have hB0 : (0 : ℝ) ≤ ((ΩB.ncard : ℝ≥0) / F.index : ℝ≥0) := NNReal.coe_nonneg _
  push_cast at r4 r5 hA0 hB0
  linarith

/-- Under a trivial common core, a normal `F` inside every part is `⊥` -/
theorem le_all_parts_eq_bot (P : Group.ExactCovering G ι) (F : Subgroup G) [F.Normal]
    (hcore : (⨅ i, (P.parts i).normalCore) = ⊥) (hF : ∀ i, F ≤ P.parts i) : F = ⊥ := by
  rw [eq_bot_iff, ← hcore]
  exact le_iInf fun i => Subgroup.normal_le_normalCore.mpr (hF i)

/-- If `G` is not solvable but `G ⧸ F` is, then `F ≠ ⊥` -/
theorem ne_bot_of_not_solvable (F : Subgroup G) [F.Normal] (hG : ¬ Group.IsSolvable G)
    (hQ : Group.IsSolvable (G ⧸ F)) : F ≠ ⊥ := by
  rintro rfl
  exact hG (Group.isSolvable_of_surjective (QuotientGroup.quotientBot (G := G)).surjective)

/-- Corollary of Theorem 6: a non-solvable `G` with such an `F` has no coset partition with
trivial common core and pairwise distinct indices. No appeal to Menon's solvable theorem. -/
theorem k235_subcase (G : Type) [Group G] [Fintype G] (hG : ¬ Group.IsSolvable G) {k : ℕ}
    (P : Group.ExactCovering G (Fin k))
    (hcore : (⨅ i : Fin k, (P.parts i).normalCore) = ⊥)
    (F : Subgroup G) [F.Normal] (hQ : Group.IsSolvable (G ⧸ F))
    (hF : ∀ H : Subgroup G, ¬ F ≤ H → ClassOK (H.relIndex F))
    (h235 : (Nat.card G).primeFactors ⊆ {2, 3, 5}) :
    ∃ i j : Fin k, i ≠ j ∧ (P.parts i).index = (P.parts j).index := by
  by_contra hne
  push Not at hne
  exact ne_bot_of_not_solvable F hG hQ
    (le_all_parts_eq_bot P F hcore (k235 G F hQ hF h235 P hne))

end K235

#print axioms K235.k235
#print axioms K235.k235_subcase

/-!
# Mixed quotients (see ../MIXED.md): Theorems 9', 10, 11, Lemma H

Everything above this point is `K235Full.lean` verbatim (see its header for provenance and
licence), with one extra Mathlib import (`Mathlib.Data.Finset.NatDivisors`). New below: namespace
`Mixed` (Lemma H on `Div(m)`, the slice argument of Theorem 11, Theorems 9', 10, 11, and the
instances F = A5, [G : F] in {14, 21, 28, 42}).
-/

open scoped BigOperators Pointwise

namespace Mixed

open Erdos274

/-- `D` is an up-set of the divisor lattice of `r`. -/
def IsUpDiv (r : ℕ) (D : Finset ℕ) : Prop :=
  D ⊆ r.divisors ∧ ∀ d ∈ D, ∀ e ∈ r.divisors, d ∣ e → e ∈ D

/-- The up-set of `Div(r)` generated by heads `H`. -/
def upDiv (r : ℕ) (H : Finset ℕ) : Finset ℕ := r.divisors.filter fun g => ∃ h ∈ H, h ∣ g

/-- `π_r(D) = Σ_{g ∈ D} φ(r/g) / r` (the density of `⋃_{g∈D} gℤ` for an up-set `D`). -/
noncomputable def piC (r : ℕ) (D : Finset ℕ) : ℚ := (∑ g ∈ D, ((r / g).totient : ℚ)) / r

/-- `W(S) = Σ_{d ∈ S} 1/d`. -/
noncomputable def Wq (S : Finset ℕ) : ℚ := ∑ d ∈ S, (d : ℚ)⁻¹

/-- `L·X = {l x : l ∈ L, x ∈ X}`. -/
def mulSet (L X : Finset ℕ) : Finset ℕ := (L ×ˢ X).image fun p => p.1 * p.2

/-- The truncated shell `Λ_A·A ∪ Λ_B·B ∪ Λ_C·U`. -/
def shell (LA LB LC A B U : Finset ℕ) : Finset ℕ := mulSet LA A ∪ mulSet LB B ∪ mulSet LC U

/-- The finite criterion of Theorem 10. -/
def Crit (r : ℕ) (LA LB LC : Finset ℕ) : Prop :=
  ∀ A B U : Finset ℕ, IsUpDiv r A → IsUpDiv r B → IsUpDiv r U → A ⊆ U → B ⊆ U → U.Nonempty →
    Wq (shell LA LB LC A B U) < max (piC r U) (piC r A + piC r B)

/-- The linear shell bound (LSB) on `Div(r₀)` with constants `cU, cA, cB`. -/
def LSB (r₀ : ℕ) (LA LB LC : Finset ℕ) (cU cA cB : ℚ) : Prop :=
  ∀ A B U : Finset ℕ, IsUpDiv r₀ A → IsUpDiv r₀ B → IsUpDiv r₀ U → A ⊆ U → B ⊆ U →
    Wq (shell LA LB LC A B U) ≤ cU * piC r₀ U + cA * piC r₀ A + cB * piC r₀ B

/-- `σ(m)/m`. -/
noncomputable def sigmaRatio (m : ℕ) : ℚ := (∑ d ∈ m.divisors, (d : ℚ)) / m

/-- Sums over the divisors of a coprime product split into a double sum. -/
theorem sum_divisors_mul_coprime {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a.Coprime b)
    (F : ℕ → M) :
    ∑ c ∈ (a * b).divisors, F c = ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, F (x * y) := by
  rw [h.divisors_mul, Finset.sum_map]
  exact (Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => F (p.1 * p.2))).trans
    (Finset.sum_product _ _ _)

/-- Weighted Chebyshev sum inequality in pairwise form. -/
theorem cheb_pairs {ι : Type*} (s : Finset ι) (w P G : ι → ℚ)
    (h : ∀ i ∈ s, ∀ j ∈ s, (G i - G j) * (w j * P i - w i * P j) ≤ 0) :
    (∑ i ∈ s, w i) * ∑ i ∈ s, G i * P i ≤ (∑ i ∈ s, G i * w i) * ∑ i ∈ s, P i := by
  have h0 : ∑ i ∈ s, ∑ j ∈ s, (G i - G j) * (w j * P i - w i * P j) ≤ 0 :=
    Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => h i hi j hj
  have e : ∑ i ∈ s, ∑ j ∈ s, (G i - G j) * (w j * P i - w i * P j) =
      2 * ((∑ i ∈ s, w i) * ∑ i ∈ s, G i * P i - (∑ i ∈ s, G i * w i) * ∑ i ∈ s, P i) := by
    have e1 : ∀ i j, (G i - G j) * (w j * P i - w i * P j) =
        (G i * P i) * w j - (G i * w i) * P j - P i * (G j * w j) + w i * (G j * P j) :=
      fun i j => by ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

theorem totient_pow_mul_le {p : ℕ} (hp : p.Prime) {i j : ℕ} (hij : i ≤ j) :
    (p ^ j).totient * p ^ i ≤ (p ^ i).totient * p ^ j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using Nat.totient_le (p ^ j)
  · rw [Nat.totient_prime_pow hp hi, Nat.totient_prime_pow hp (lt_of_lt_of_le hi hij)]
    have e : p ^ (j - 1) * (p - 1) * p ^ i = (p - 1) * p ^ (j - 1 + i) := by ring
    have e' : p ^ (i - 1) * (p - 1) * p ^ j = (p - 1) * p ^ (i - 1 + j) := by ring
    rw [e, e', show j - 1 + i = i - 1 + j by omega]

/-- Chebyshev on the chain `Div(p^n)`. -/
theorem cheb_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) (g : ℕ → ℚ)
    (hg : ∀ c ∈ (p ^ n).divisors, ∀ c' ∈ (p ^ n).divisors, c ∣ c' → g c' ≤ g c) :
    ((p ^ n : ℕ) : ℚ) * ∑ c ∈ (p ^ n).divisors, g c * c ≤
      (∑ c ∈ (p ^ n).divisors, (c : ℚ)) * ∑ c ∈ (p ^ n).divisors, g c * (c.totient : ℚ) := by
  have hsum : ∑ i ∈ Finset.range (n + 1), (((p ^ i).totient : ℕ) : ℚ) = ((p ^ n : ℕ) : ℚ) := by
    have h := Nat.sum_totient (p ^ n)
    rw [Nat.divisors_prime_pow hp, Finset.sum_map] at h
    exact_mod_cast h
  have hmem : ∀ i ∈ Finset.range (n + 1), p ^ i ∈ (p ^ n).divisors := fun i hi =>
    Nat.mem_divisors.2 ⟨pow_dvd_pow p (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
      pow_ne_zero _ hp.ne_zero⟩
  have key := cheb_pairs (Finset.range (n + 1)) (fun i => (((p ^ i).totient : ℕ) : ℚ))
    (fun i => ((p ^ i : ℕ) : ℚ)) (fun i => g (p ^ i)) (by
      intro i hi j hj
      rcases le_total i j with h | h
      · have h1 : g (p ^ j) ≤ g (p ^ i) := hg _ (hmem i hi) _ (hmem j hj) (pow_dvd_pow p h)
        have h2 : (((p ^ j).totient : ℕ) : ℚ) * ((p ^ i : ℕ) : ℚ) ≤
            (((p ^ i).totient : ℕ) : ℚ) * ((p ^ j : ℕ) : ℚ) := by
          exact_mod_cast totient_pow_mul_le hp h
        exact mul_nonpos_iff.2 (Or.inl ⟨by linarith, by linarith⟩)
      · have h1 : g (p ^ i) ≤ g (p ^ j) := hg _ (hmem j hj) _ (hmem i hi) (pow_dvd_pow p h)
        have h2 : (((p ^ i).totient : ℕ) : ℚ) * ((p ^ j : ℕ) : ℚ) ≤
            (((p ^ j).totient : ℕ) : ℚ) * ((p ^ i : ℕ) : ℚ) := by
          exact_mod_cast totient_pow_mul_le hp h
        exact mul_nonpos_iff.2 (Or.inr ⟨by linarith, by linarith⟩))
  rw [hsum] at key
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  push_cast at key ⊢
  linarith

/-- **Chebyshev/Harris on `Div(m)`** in the reindexed form `c = m/b`: for `g` decreasing under
divisibility, `m · Σ_{c|m} g(c) c ≤ σ(m) · Σ_{c|m} g(c) φ(c)`. -/
theorem cheb_div (m : ℕ) : 0 < m → ∀ g : ℕ → ℚ,
    (∀ c ∈ m.divisors, ∀ c' ∈ m.divisors, c ∣ c' → g c' ≤ g c) →
    (m : ℚ) * ∑ c ∈ m.divisors, g c * c ≤
      (∑ c ∈ m.divisors, (c : ℚ)) * ∑ c ∈ m.divisors, g c * (c.totient : ℚ) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp _ =>
    intro _ g hg
    exact cheb_prime_pow hp n g hg
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _ g _; simp
  | coprime a b ha hb hab IHa IHb =>
    intro _ g hg
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hmemab : ∀ x ∈ a.divisors, ∀ y ∈ b.divisors, x * y ∈ (a * b).divisors :=
      fun x hx y hy => Nat.mem_divisors.2 ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx)
        (Nat.dvd_of_mem_divisors hy), mul_ne_zero ha0 hb0⟩
    set A : ℕ → ℚ := fun x => ∑ y ∈ b.divisors, g (x * y) * (y.totient : ℚ) with hA
    have hstep1 : ∀ x ∈ a.divisors, (b : ℚ) * ∑ y ∈ b.divisors, g (x * y) * y ≤
        (∑ y ∈ b.divisors, (y : ℚ)) * A x := fun x hx =>
      IHb (by omega) (fun y => g (x * y)) fun c hc c' hc' hcc' =>
        hg _ (hmemab x hx c hc) _ (hmemab x hx c' hc') (mul_dvd_mul_left x hcc')
    have hstep2 : (a : ℚ) * ∑ x ∈ a.divisors, A x * x ≤
        (∑ x ∈ a.divisors, (x : ℚ)) * ∑ x ∈ a.divisors, A x * (x.totient : ℚ) :=
      IHa (by omega) A fun c hc c' hc' hcc' => Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_right
          (hg _ (hmemab c hc y hy) _ (hmemab c' hc' y hy) (mul_dvd_mul_right hcc' y))
          (Nat.cast_nonneg _)
    have eL : ∑ c ∈ (a * b).divisors, g c * c =
        ∑ x ∈ a.divisors, (x : ℚ) * ∑ y ∈ b.divisors, g (x * y) * y := by
      rw [sum_divisors_mul_coprime hab (fun c => g c * (c : ℚ))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast
      ring
    have eS : ∑ c ∈ (a * b).divisors, (c : ℚ) =
        (∑ x ∈ a.divisors, (x : ℚ)) * ∑ y ∈ b.divisors, (y : ℚ) := by
      rw [sum_divisors_mul_coprime hab (fun c => (c : ℚ)), Finset.sum_mul_sum]
      push_cast
      rfl
    have eR : ∑ c ∈ (a * b).divisors, g c * (c.totient : ℚ) =
        ∑ x ∈ a.divisors, A x * (x.totient : ℚ) := by
      rw [sum_divisors_mul_coprime hab (fun c => g c * (c.totient : ℚ))]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hc : x.Coprime y := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hx)
        (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hy) hab)
      rw [Nat.totient_mul hc]
      push_cast
      ring
    rw [eL, eS, eR]
    have hsb : 0 ≤ ∑ y ∈ b.divisors, (y : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    calc ((a * b : ℕ) : ℚ) * ∑ x ∈ a.divisors, (x : ℚ) * ∑ y ∈ b.divisors, g (x * y) * y
        = (a : ℚ) * ∑ x ∈ a.divisors, (x : ℚ) * ((b : ℚ) * ∑ y ∈ b.divisors, g (x * y) * y) := by
          push_cast
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ ≤ (a : ℚ) * ∑ x ∈ a.divisors, (x : ℚ) * ((∑ y ∈ b.divisors, (y : ℚ)) * A x) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (hstep1 x hx) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = (∑ y ∈ b.divisors, (y : ℚ)) * ((a : ℚ) * ∑ x ∈ a.divisors, A x * x) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ ≤ (∑ y ∈ b.divisors, (y : ℚ)) *
          ((∑ x ∈ a.divisors, (x : ℚ)) * ∑ x ∈ a.divisors, A x * (x.totient : ℚ)) := by
          gcongr
      _ = _ := by ring

theorem div_dvd_div_of_dvd {m c c' : ℕ} (hcc' : c ∣ c') (hc'm : c' ∣ m) (hc : 0 < c)
    (hm : m ≠ 0) : m / c' ∣ m / c := by
  obtain ⟨t, rfl⟩ := hcc'
  obtain ⟨k, rfl⟩ := hc'm
  have ht : 0 < t := Nat.pos_of_ne_zero fun h => hm (by simp [h])
  rw [Nat.mul_div_cancel_left _ (Nat.mul_pos hc ht), mul_assoc, Nat.mul_div_cancel_left _ hc]
  exact Dvd.intro_left t rfl

theorem div_mem_divisors {m c : ℕ} (hc : c ∈ m.divisors) : m / c ∈ m.divisors := by
  have hm := (Nat.mem_divisors.1 hc).2
  exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hc), hm⟩

/-- **Lemma H** (Harris/Chebyshev on `Div(m)` with the product measure `φ(m/b)/m`): for `f ≥ 0`
increasing under divisibility, `Σ_{b|m} f(b)/b ≤ (σ(m)/m) Σ_{b|m} f(b) φ(m/b)/m`. -/
theorem harris_div (m : ℕ) (hm : 0 < m) (f : ℕ → ℚ)
    (hf0 : ∀ b ∈ m.divisors, 0 ≤ f b)
    (hfmono : ∀ b ∈ m.divisors, ∀ b' ∈ m.divisors, b ∣ b' → f b ≤ f b') :
    ∑ b ∈ m.divisors, f b / b ≤
      sigmaRatio m * ∑ b ∈ m.divisors, f b * ((m / b).totient : ℚ) / m := by
  have hm0 : m ≠ 0 := hm.ne'
  have key := cheb_div m hm (fun c => f (m / c)) fun c hc c' hc' hcc' =>
    hfmono _ (div_mem_divisors hc') _ (div_mem_divisors hc)
      (div_dvd_div_of_dvd hcc' (Nat.dvd_of_mem_divisors hc') (Nat.pos_of_mem_divisors hc) hm0)
  have e1 : ∑ c ∈ m.divisors, f (m / c) * (c : ℚ) = (m : ℚ) * ∑ b ∈ m.divisors, f b / b := by
    calc ∑ c ∈ m.divisors, f (m / c) * (c : ℚ)
        = ∑ c ∈ m.divisors, f (m / c) * ((m / (m / c) : ℕ) : ℚ) :=
          Finset.sum_congr rfl fun c hc => by
            rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hc) hm0]
      _ = ∑ b ∈ m.divisors, f b * ((m / b : ℕ) : ℚ) :=
          Nat.sum_div_divisors m (fun b => f b * ((m / b : ℕ) : ℚ))
      _ = (m : ℚ) * ∑ b ∈ m.divisors, f b / b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hb).ne'
          rw [Nat.cast_div (Nat.dvd_of_mem_divisors hb) hb0]
          field_simp
  have e2 : ∑ c ∈ m.divisors, f (m / c) * (c.totient : ℚ) =
      ∑ b ∈ m.divisors, f b * ((m / b).totient : ℚ) := by
    rw [← Nat.sum_div_divisors m (fun b => f b * ((m / b).totient : ℚ))]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hc) hm0]
  rw [e1, e2] at key
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  rw [sigmaRatio, ← Finset.sum_div, div_mul_div_comm, le_div_iff₀ (by positivity)]
  linarith

/-- Corollary of Lemma H with `f = 1_D`: `Σ_{g∈D} 1/g ≤ (σ(r)/r) π_r(D)` for an up-set `D`. -/
theorem harris_upDiv (r : ℕ) (hr : 0 < r) (D : Finset ℕ) (hD : IsUpDiv r D) :
    Wq D ≤ sigmaRatio r * piC r D := by
  classical
  have h := harris_div r hr (fun b => if b ∈ D then 1 else 0)
    (fun b _ => by positivity) fun b _ b' hb' hbb' => by
      by_cases hb : b ∈ D
      · simp [hb, hD.2 b hb b' hb' hbb']
      · simp only [hb, if_false]
        positivity
  have hD' : r.divisors.filter (· ∈ D) = D := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hD.1]
  simp only [ite_div, ite_mul, one_div, one_mul, zero_div, zero_mul] at h
  rw [← Finset.sum_filter, ← Finset.sum_filter, hD'] at h
  rw [Wq, piC, Finset.sum_div]
  exact h

/-! ### Slices `X_b` and the product step (Theorem 11, group-free) -/

/-- The slice `X_b = {g₀ ∣ r₀ : g₀ b ∈ X}`. -/
def slice (r₀ : ℕ) (X : Finset ℕ) (b : ℕ) : Finset ℕ := r₀.divisors.filter fun g₀ => g₀ * b ∈ X

theorem mul_mem_divisors_mul {r₀ m x y : ℕ} (hx : x ∈ r₀.divisors) (hy : y ∈ m.divisors) :
    x * y ∈ (r₀ * m).divisors :=
  Nat.mem_divisors.2 ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx) (Nat.dvd_of_mem_divisors hy),
    mul_ne_zero (Nat.mem_divisors.1 hx).2 (Nat.mem_divisors.1 hy).2⟩

theorem slice_isUpDiv {r₀ m : ℕ} {X : Finset ℕ} (hX : IsUpDiv (r₀ * m) X) {b : ℕ}
    (hb : b ∈ m.divisors) : IsUpDiv r₀ (slice r₀ X b) := by
  refine ⟨Finset.filter_subset _ _, fun d hd e he hde => ?_⟩
  obtain ⟨-, hdX⟩ := Finset.mem_filter.1 hd
  exact Finset.mem_filter.2 ⟨he, hX.2 _ hdX _ (mul_mem_divisors_mul he hb)
    (mul_dvd_mul_right hde b)⟩

theorem slice_mono_b {r₀ m : ℕ} {X : Finset ℕ} (hX : IsUpDiv (r₀ * m) X) {b b' : ℕ}
    (hb' : b' ∈ m.divisors) (hbb' : b ∣ b') : slice r₀ X b ⊆ slice r₀ X b' := by
  intro d hd
  obtain ⟨hdr, hdX⟩ := Finset.mem_filter.1 hd
  exact Finset.mem_filter.2 ⟨hdr, hX.2 _ hdX _ (mul_mem_divisors_mul hdr hb')
    (mul_dvd_mul_left d hbb')⟩

theorem slice_mono_X {r₀ b : ℕ} {X Y : Finset ℕ} (h : X ⊆ Y) : slice r₀ X b ⊆ slice r₀ Y b :=
  fun d hd => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hd).1, h (Finset.mem_filter.1 hd).2⟩

theorem piC_nonneg (r : ℕ) (D : Finset ℕ) : 0 ≤ piC r D :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem piC_mono (r : ℕ) {D D' : Finset ℕ} (h : D ⊆ D') : piC r D ≤ piC r D' :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem Wq_nonneg (S : Finset ℕ) : 0 ≤ Wq S :=
  Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)

theorem Wq_mono {S T : Finset ℕ} (h : S ⊆ T) : Wq S ≤ Wq T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => inv_nonneg.2 (Nat.cast_nonneg _)

theorem Wq_union_le (S T : Finset ℕ) : Wq (S ∪ T) ≤ Wq S + Wq T := by
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := fun d : ℕ => (d : ℚ)⁻¹)
  have h0 := Wq_nonneg (S ∩ T)
  unfold Wq at *
  linarith

theorem Wq_biUnion_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset ℕ) :
    Wq (s.biUnion t) ≤ ∑ i ∈ s, Wq (t i) := by
  induction s using Finset.induction_on with
  | empty => simp [Wq]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (Wq_union_le _ _).trans (by linarith)

theorem Wq_image_mul (S : Finset ℕ) {b : ℕ} (hb : 0 < b) :
    Wq (S.image (· * b)) = Wq S / b := by
  rw [Wq, Wq, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  push_cast
  rw [mul_inv, div_eq_mul_inv]

theorem mulSet_mem_slice {L X : Finset ℕ} {r₀ m x : ℕ} (hcop : r₀.Coprime m) (hr₀ : r₀ ≠ 0)
    (hm : m ≠ 0) (hX : X ⊆ (r₀ * m).divisors) (hx : x ∈ mulSet L X) :
    ∃ b ∈ m.divisors, ∃ y ∈ mulSet L (slice r₀ X b), y * b = x := by
  obtain ⟨⟨l, g⟩, hp, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨hl, hgX⟩ := Finset.mem_product.1 hp
  have hg : g = Nat.gcd g r₀ * Nat.gcd g m := by
    rw [← hcop.gcd_mul g, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors (hX hgX))]
  refine ⟨Nat.gcd g m, Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hm⟩, l * Nat.gcd g r₀,
    Finset.mem_image.2 ⟨(l, Nat.gcd g r₀), Finset.mem_product.2 ⟨hl, Finset.mem_filter.2
      ⟨Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hr₀⟩, by rw [← hg]; exact hgX⟩⟩, rfl⟩, ?_⟩
  change l * Nat.gcd g r₀ * Nat.gcd g m = l * g
  rw [mul_assoc, ← hg]

theorem shell_subset {LA LB LC A B U : Finset ℕ} {r₀ m : ℕ} (hcop : r₀.Coprime m)
    (hr₀ : r₀ ≠ 0) (hm : m ≠ 0) (hA : A ⊆ (r₀ * m).divisors) (hB : B ⊆ (r₀ * m).divisors)
    (hU : U ⊆ (r₀ * m).divisors) :
    shell LA LB LC A B U ⊆ m.divisors.biUnion fun b =>
      (shell LA LB LC (slice r₀ A b) (slice r₀ B b) (slice r₀ U b)).image (· * b) := by
  intro x hx
  simp only [shell, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨b, hb, y, hy, rfl⟩ := mulSet_mem_slice hcop hr₀ hm hA hx
    exact Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨y, by
      simp only [shell, Finset.mem_union]; exact Or.inl (Or.inl hy), rfl⟩⟩
  · obtain ⟨b, hb, y, hy, rfl⟩ := mulSet_mem_slice hcop hr₀ hm hB hx
    exact Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨y, by
      simp only [shell, Finset.mem_union]; exact Or.inl (Or.inr hy), rfl⟩⟩
  · obtain ⟨b, hb, y, hy, rfl⟩ := mulSet_mem_slice hcop hr₀ hm hU hx
    exact Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨y, by
      simp only [shell, Finset.mem_union]; exact Or.inr hy, rfl⟩⟩

/-- `π_r(X) = Σ_{b|m} ρ(b) π_{r₀}(X_b)` with `ρ(b) = φ(m/b)/m`. -/
theorem piC_split {r₀ m : ℕ} (hcop : r₀.Coprime m) (hr₀ : 0 < r₀) (hm : 0 < m) {X : Finset ℕ}
    (hX : X ⊆ (r₀ * m).divisors) :
    piC (r₀ * m) X = ∑ b ∈ m.divisors, ((m / b).totient : ℚ) / m * piC r₀ (slice r₀ X b) := by
  classical
  have h1 : ∑ g ∈ X, (((r₀ * m) / g).totient : ℚ) = ∑ x ∈ r₀.divisors, ∑ y ∈ m.divisors,
      if x * y ∈ X then ((r₀ / x).totient : ℚ) * ((m / y).totient : ℚ) else 0 := by
    have h0 : ∑ g ∈ X, (((r₀ * m) / g).totient : ℚ) = ∑ c ∈ (r₀ * m).divisors,
        if c ∈ X then (((r₀ * m) / c).totient : ℚ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hX]
    rw [h0, sum_divisors_mul_coprime hcop]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hx' := Nat.dvd_of_mem_divisors hx
    have hy' := Nat.dvd_of_mem_divisors hy
    have hc : (r₀ / x).Coprime (m / y) := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hx')
      (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hy') hcop)
    split_ifs
    · rw [← Nat.div_mul_div_comm hx' hy', Nat.totient_mul hc]
      push_cast
      rfl
    · rfl
  have hr : (0 : ℚ) < r₀ := by exact_mod_cast hr₀
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  rw [piC, h1, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [piC, slice, Finset.sum_filter, mul_div_assoc', Finset.mul_sum, Finset.sum_div,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · push_cast
    field_simp
  · simp

theorem piC_pos {r : ℕ} (hr : 0 < r) {U : Finset ℕ} (hU : U ⊆ r.divisors) (hne : U.Nonempty) :
    0 < piC r U := by
  obtain ⟨g, hg⟩ := hne
  have hgr := Nat.dvd_of_mem_divisors (hU hg)
  have h1 : 0 < (r / g).totient :=
    Nat.totient_pos.2 (Nat.div_pos (Nat.le_of_dvd hr hgr) (Nat.pos_of_mem_divisors (hU hg)))
  refine div_pos (lt_of_lt_of_le (by exact_mod_cast h1) (Finset.single_le_sum
    (f := fun g => ((r / g).totient : ℚ)) (fun _ _ => Nat.cast_nonneg _) hg))
    (by exact_mod_cast hr)

/-- **Theorem 11, group-free core**: LSB on `Div(r₀)` and Lemma H on `Div(m)` give `Crit(r₀ m)`. -/
theorem crit_of_lsb (LA LB LC : Finset ℕ) (r₀ m : ℕ) (hr₀ : 0 < r₀) (hm : 0 < m)
    (hcop : r₀.Coprime m) (cU cA cB : ℚ) (hcU : 0 ≤ cU) (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hlsb : LSB r₀ LA LB LC cU cA cB) (hlt : sigmaRatio m * (cU + max cA cB) < 1) :
    Crit (r₀ * m) LA LB LC := by
  classical
  intro A B U hA hB hU hAU hBU hUne
  set f : ℕ → ℚ := fun b => cU * piC r₀ (slice r₀ U b) + cA * piC r₀ (slice r₀ A b) +
    cB * piC r₀ (slice r₀ B b) with hf
  have hW : Wq (shell LA LB LC A B U) ≤ ∑ b ∈ m.divisors, f b / b := by
    refine (Wq_mono (shell_subset hcop hr₀.ne' hm.ne' hA.1 hB.1 hU.1)).trans
      ((Wq_biUnion_le _ _).trans (Finset.sum_le_sum fun b hb => ?_))
    rw [Wq_image_mul _ (Nat.pos_of_mem_divisors hb)]
    exact div_le_div_of_nonneg_right (hlsb _ _ _ (slice_isUpDiv hA hb) (slice_isUpDiv hB hb)
      (slice_isUpDiv hU hb) (slice_mono_X hAU) (slice_mono_X hBU)) (Nat.cast_nonneg _)
  have hH := harris_div m hm f
    (fun b _ => add_nonneg (add_nonneg (mul_nonneg hcU (piC_nonneg _ _))
      (mul_nonneg hcA (piC_nonneg _ _))) (mul_nonneg hcB (piC_nonneg _ _)))
    (fun b _ b' hb' hbb' => add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (piC_mono _ (slice_mono_b hU hb' hbb')) hcU)
      (mul_le_mul_of_nonneg_left (piC_mono _ (slice_mono_b hA hb' hbb')) hcA))
      (mul_le_mul_of_nonneg_left (piC_mono _ (slice_mono_b hB hb' hbb')) hcB))
  have hsplit : ∑ b ∈ m.divisors, f b * ((m / b).totient : ℚ) / m =
      cU * piC (r₀ * m) U + cA * piC (r₀ * m) A + cB * piC (r₀ * m) B := by
    rw [piC_split hcop hr₀ hm hU.1, piC_split hcop hr₀ hm hA.1, piC_split hcop hr₀ hm hB.1,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hf]
    ring
  rw [hsplit] at hH
  set M := max (piC (r₀ * m) U) (piC (r₀ * m) A + piC (r₀ * m) B) with hMdef
  have hM : 0 < M := lt_of_lt_of_le (piC_pos (Nat.mul_pos hr₀ hm) hU.1 hUne) (le_max_left _ _)
  have hs : 0 ≤ sigmaRatio m := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _)
  set mx := max cA cB with hmx
  have hcomb : cU * piC (r₀ * m) U + cA * piC (r₀ * m) A + cB * piC (r₀ * m) B ≤
      (cU + mx) * M := by
    have h1 : cU * piC (r₀ * m) U ≤ cU * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hcU
    have h2 : cA * piC (r₀ * m) A ≤ mx * piC (r₀ * m) A :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (piC_nonneg _ _)
    have h3 : cB * piC (r₀ * m) B ≤ mx * piC (r₀ * m) B :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (piC_nonneg _ _)
    have h4 : mx * (piC (r₀ * m) A + piC (r₀ * m) B) ≤ mx * M :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (le_trans hcA (le_max_left _ _))
    nlinarith
  calc Wq (shell LA LB LC A B U) ≤ sigmaRatio m * ((cU + mx) * M) :=
        hW.trans (hH.trans (mul_le_mul_of_nonneg_left hcomb hs))
    _ = (sigmaRatio m * (cU + mx)) * M := by ring
    _ < 1 * M := mul_lt_mul_of_pos_right hlt hM
    _ = M := one_mul M

/-! ### Up-sets generated by heads -/

theorem upDiv_isUpDiv (r : ℕ) (H : Finset ℕ) : IsUpDiv r (upDiv r H) := by
  refine ⟨Finset.filter_subset _ _, fun d hd e he hde => ?_⟩
  obtain ⟨-, h, hh, hhd⟩ := Finset.mem_filter.1 hd
  exact Finset.mem_filter.2 ⟨he, h, hh, hhd.trans hde⟩

theorem upDiv_mono (r : ℕ) {H H' : Finset ℕ} (h : H ⊆ H') : upDiv r H ⊆ upDiv r H' := by
  intro d hd
  obtain ⟨hdr, g, hg, hgd⟩ := Finset.mem_filter.1 hd
  exact Finset.mem_filter.2 ⟨hdr, g, h hg, hgd⟩

theorem mem_upDiv_self {r h : ℕ} {H : Finset ℕ} (hr : r ≠ 0) (hh : h ∈ H) (hhr : h ∣ r) :
    h ∈ upDiv r H :=
  Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hhr, hr⟩, h, hh, dvd_rfl⟩

open Classical in
/-- Double counting: if every point of `Ω*` lies in sets `Ω_λ` whose `1/λ` sum to at most `s`,
then `Σ_λ |Ω_λ|/λ ≤ s·|Ω*|`. -/
theorem sum_inv_mul_ncard_le {α : Type*} [Fintype α] (Λ : Finset ℕ) (Ω : ℕ → Set α)
    (Ωall : Set α) (hsub : ∀ l ∈ Λ, Ω l ⊆ Ωall) (s : ℚ)
    (hS : ∀ y ∈ Ωall, ∑ l ∈ Λ.filter (fun l => y ∈ Ω l), (l : ℚ)⁻¹ ≤ s) :
    ∑ l ∈ Λ, (l : ℚ)⁻¹ * (Ω l).ncard ≤ s * Ωall.ncard := by
  classical
  have hcard : ∀ X : Set α, (X.ncard : ℚ) = ∑ y : α, if y ∈ X then (1 : ℚ) else 0 := by
    intro X
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card', ← Set.filter_mem_univ_eq_toFinset]
  simp only [hcard, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_filter]
  split_ifs with hy
  · exact hS y hy
  · have : Λ.filter (fun l => y ∈ Ω l) = ∅ := Finset.filter_eq_empty_iff.2 fun l hl hyl =>
      hy (hsub l hl hyl)
    rw [this, Finset.sum_empty]

/-! ### Group side -/

section Group

variable {G : Type} [Group G] [Fintype G] {κ : Type} [Fintype κ]
  (P : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]

omit [F.Normal] in
/-- `|Ω|/[G:F] ≤ Σ_{j∈T} 1/[G:H_j]` in `ℚ` (from `SevenJoin.ncard_div_le`). -/
theorem ncard_div_le_q (Ω : Set (G ⧸ F)) (T : Finset κ)
    (hΩ : Nat.card F * Ω.ncard ≤ ∑ j ∈ T, Nat.card (P.parts j)) :
    (Ω.ncard : ℚ) / F.index ≤ ∑ j ∈ T, ((P.parts j).index : ℚ)⁻¹ := by
  have hn0 : (0 : ℚ) < F.index := by
    exact_mod_cast Nat.pos_of_ne_zero F.index_ne_zero_of_finite
  have hG : (Nat.card F : ℚ) * F.index = Nat.card G := by
    exact_mod_cast Subgroup.card_mul_index F
  have hterm : ∀ j, ((P.parts j).index : ℚ)⁻¹ = Nat.card (P.parts j) / Nat.card G := fun j => by
    have h : (Nat.card (P.parts j) : ℚ) * (P.parts j).index = Nat.card G := by
      exact_mod_cast (P.parts j).card_mul_index
    have hi : ((P.parts j).index : ℚ) ≠ 0 := by
      exact_mod_cast (P.parts j).index_ne_zero_of_finite
    have hc : (Nat.card (P.parts j) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := P.parts j)).ne'
    rw [← h]
    field_simp
  simp only [hterm, ← Finset.sum_div]
  have hΩ' : (Nat.card F : ℚ) * Ω.ncard ≤ ∑ j ∈ T, (Nat.card (P.parts j) : ℚ) := by
    exact_mod_cast hΩ
  have hG0 : (0 : ℚ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_div_iff₀ hn0 hG0, ← hG]
  calc (Ω.ncard : ℚ) * (Nat.card F * F.index) = (Nat.card F * Ω.ncard) * F.index := by ring
    _ ≤ (∑ j ∈ T, (Nat.card (P.parts j) : ℚ)) * F.index := by gcongr

omit [F.Normal] in
/-- `|⋃_{j∈T} X_j|/r ≤ ν` when all parts of `T` are non-universal. -/
theorem ncard_div_le_nu (T : Finset κ) (hT : ∀ j ∈ T, ¬ F ≤ P.parts j) :
    ((⋃ j ∈ T, QuotientShadow.shadow P F j).ncard : ℚ) / F.index ≤
      ∑ j ∈ QuotientShadow.nonUniv P F, ((P.parts j).index : ℚ)⁻¹ := by
  classical
  refine ncard_div_le_q P F _ _ (SevenJoin.card_mul_ncard_le_of_meet P F _ _ fun k δ hδ hδk => ?_)
  obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.mp hδ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SevenJoin.not_le_of_meet P F (hT j hj) hδj hδk⟩

/-- **Count form of Sun's bound** (from `L2Shell.sun_bound`): for any family `T` of parts,
`r · π_r(↑heads) ≤ |⋃_{j∈T} X_j|`. -/
theorem sun_count [Group.IsSolvable (G ⧸ F)] (T : Finset κ) :
    (F.index : ℚ) * piC F.index (upDiv F.index (T.image (SevenJoin.head P F))) ≤
      ((⋃ j ∈ T, QuotientShadow.shadow P F j).ncard : ℚ) := by
  classical
  have hr : F.index ≠ 0 := F.index_ne_zero_of_finite
  have hrq : (F.index : ℚ) ≠ 0 := by exact_mod_cast hr
  have hH : ∀ h ∈ T.image (SevenJoin.head P F), h ∣ F.index := by
    intro h hh
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hh
    exact SevenJoin.head_dvd_index P F j
  have himg : (T.image (SevenJoin.head P F)).image (F.index / ·) = T.image (QuotientShadow.sz P F) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun j _ => SevenJoin.index_div_head P F j
  have hsum := DivisorWeight.sum_totient_heads hr _ hH
  rw [himg] at hsum
  have hμ := ShellCore.sun_bound P F T
  rw [← hsum] at hμ
  have e : (F.index : ℚ) * piC F.index (upDiv F.index (T.image (SevenJoin.head P F))) =
      ((∑ e ∈ F.index.divisors, (if ∃ h ∈ T.image (SevenJoin.head P F), h ∣ e then
        (F.index / e).totient else 0) : ℕ) : ℚ) := by
    rw [piC, mul_div_cancel₀ _ hrq, upDiv, Finset.sum_filter]
    push_cast
    rfl
  rw [e]
  exact_mod_cast hμ

omit [Fintype G] [F.Normal] in
/-- `ν = Σ_{j∈J} 1/d_j` is the weight of the index set, and it lies below `W` of any superset. -/
theorem nu_le_Wq (S : Finset ℕ)
    (hdist : ∀ i j, i ≠ j → (P.parts i).index ≠ (P.parts j).index)
    (hS : ∀ j ∈ QuotientShadow.nonUniv P F, (P.parts j).index ∈ S) :
    ∑ j ∈ QuotientShadow.nonUniv P F, ((P.parts j).index : ℚ)⁻¹ ≤ Wq S := by
  classical
  rw [← Finset.sum_image (f := fun d : ℕ => (d : ℚ)⁻¹) (g := fun j => (P.parts j).index)
    fun a _ b _ hab => by by_contra h; exact hdist a b h hab]
  exact Wq_mono fun d hd => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
    exact hS j hj

/-- **Theorem 10** (finite truncated shell criterion). No smoothness of `|G|` is needed. -/
theorem mixed_crit [Group.IsSolvable (G ⧸ F)] (LA LB LC : Finset ℕ) (hLA : LA ⊆ {5})
    (hcop : ∀ l ∈ LB, Nat.Coprime 5 l)
    (hF : ∀ H : Subgroup G, ¬ F ≤ H → H.relIndex F ∈ LA ∪ LB ∪ LC)
    (hcrit : Crit F.index LA LB LC)
    (hdist : ∀ i j, i ≠ j → (P.parts i).index ≠ (P.parts j).index) :
    ∀ i, F ≤ P.parts i := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  set r := F.index with hrdef
  have hr : r ≠ 0 := F.index_ne_zero_of_finite
  have hrq : (0 : ℚ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  set J := QuotientShadow.nonUniv P F with hJdef
  have hmemJ : ∀ j, j ∈ J ↔ ¬ F ≤ P.parts j := fun j => by
    simp [hJdef, QuotientShadow.nonUniv]
  set hd := SevenJoin.head P F with hhd
  set loc := SevenJoin.loc P F with hloc
  set JA := J.filter (fun j => loc j ∈ LA) with hJA
  set JB := J.filter (fun j => loc j ∈ LB) with hJB
  set U := upDiv r (J.image hd) with hU
  set A := upDiv r (JA.image hd) with hA
  set B := upDiv r (JB.image hd) with hB
  have hhdr : ∀ j, hd j ∣ r := fun j => SevenJoin.head_dvd_index P F j
  have hAU : A ⊆ U := upDiv_mono r (Finset.image_subset_image (Finset.filter_subset _ _))
  have hBU : B ⊆ U := upDiv_mono r (Finset.image_subset_image (Finset.filter_subset _ _))
  have hUne : U.Nonempty := ⟨hd i0, mem_upDiv_self hr
    (Finset.mem_image_of_mem hd ((hmemJ i0).2 hi0)) (hhdr i0)⟩
  -- the indices lie in the shell
  have hV : ∀ j ∈ J, (P.parts j).index ∈ shell LA LB LC A B U := by
    intro j hj
    have hidx : (P.parts j).index = loc j * hd j := by
      rw [SevenJoin.index_eq_head_mul_loc P F j, mul_comm]
    have hl := hF _ ((hmemJ j).1 hj)
    change loc j ∈ LA ∪ LB ∪ LC at hl
    simp only [shell, Finset.mem_union, mulSet, Finset.mem_image, Finset.mem_product]
    rcases Finset.mem_union.1 hl with hl | hl
    · rcases Finset.mem_union.1 hl with hl | hl
      · exact Or.inl (Or.inl ⟨(loc j, hd j), ⟨hl, mem_upDiv_self hr (Finset.mem_image_of_mem hd
          (Finset.mem_filter.2 ⟨hj, hl⟩)) (hhdr j)⟩, hidx.symm⟩)
      · exact Or.inl (Or.inr ⟨(loc j, hd j), ⟨hl, mem_upDiv_self hr (Finset.mem_image_of_mem hd
          (Finset.mem_filter.2 ⟨hj, hl⟩)) (hhdr j)⟩, hidx.symm⟩)
    · exact Or.inr ⟨(loc j, hd j), ⟨hl, mem_upDiv_self hr (Finset.mem_image_of_mem hd hj)
        (hhdr j)⟩, hidx.symm⟩
  have hν := nu_le_Wq P F (shell LA LB LC A B U) hdist hV
  set ν := ∑ j ∈ QuotientShadow.nonUniv P F, ((P.parts j).index : ℚ)⁻¹ with hνdef
  -- Sun on J
  have hSunU : piC r U ≤ ν := by
    have h1 := sun_count P F J
    have h2 := ncard_div_le_nu P F J fun j hj => (hmemJ j).1 hj
    rw [← hrdef] at h1 h2
    rw [div_le_iff₀ hrq] at h2
    nlinarith
  -- fibre separation and Sun on J_A, J_B
  set ΩA := ⋃ j ∈ JA, QuotientShadow.shadow P F j with hΩA
  set ΩB := ⋃ j ∈ JB, QuotientShadow.shadow P F j with hΩB
  have hdisj : Disjoint ΩA ΩB := by
    rw [Set.disjoint_left]
    intro δ hδA hδB
    obtain ⟨i, hi, hδi⟩ := Set.mem_iUnion₂.1 hδA
    obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.1 hδB
    have hi5 : loc i = 5 := Finset.mem_singleton.1 (hLA (Finset.mem_filter.1 hi).2)
    have hj5 : Nat.Coprime 5 (loc j) := hcop _ (Finset.mem_filter.1 hj).2
    have hij : i ≠ j := fun h => by
      rw [h] at hi5
      rw [hi5] at hj5
      exact absurd hj5 (by norm_num)
    rw [K235.shadow_eq_img] at hδi hδj
    exact Set.disjoint_left.1 (K235.fibre_separation F P hij hi5 hj5) hδi hδj
  have hAB : piC r A + piC r B ≤ ν := by
    have h1 := sun_count P F JA
    have h2 := sun_count P F JB
    have hunion : ΩA ∪ ΩB = ⋃ j ∈ JA ∪ JB, QuotientShadow.shadow P F j := by
      rw [hΩA, hΩB, Finset.set_biUnion_union]
    have h3 := ncard_div_le_nu P F (JA ∪ JB) fun j hj => by
      rcases Finset.mem_union.1 hj with h | h
      exacts [(hmemJ j).1 (Finset.mem_filter.1 h).1, (hmemJ j).1 (Finset.mem_filter.1 h).1]
    rw [← hrdef] at h1 h2 h3
    rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      div_le_iff₀ hrq] at h3
    push_cast at h3
    nlinarith
  have hc := hcrit A B U (upDiv_isUpDiv _ _) (upDiv_isUpDiv _ _) (upDiv_isUpDiv _ _) hAU hBU hUne
  have hmax : max (piC r U) (piC r A + piC r B) ≤ ν := max_le hSunU hAB
  linarith

/-- Fibre separation for any coprime pair of local indices (the proof of
`K235.fibre_separation`, with `5` replaced by `[F : H_i ⊓ F]`). -/
theorem fibre_sep_coprime {i j : κ} (hij : i ≠ j)
    (hcp : Nat.Coprime ((P.parts i).relIndex F) ((P.parts j).relIndex F)) :
    Disjoint (K235.img F P i) (K235.img F P j) := by
  set Hi := P.parts i with hHi
  set Hj := P.parts j with hHj
  set l := Hi.relIndex F with hl
  have hl0 : l ≠ 0 := Subgroup.index_ne_zero_of_finite (H := Hi.subgroupOf F)
  have e1 := Subgroup.relIndex_inf_mul_relIndex Hi Hj F
  have e2 := Subgroup.relIndex_inf_mul_relIndex Hj Hi F
  rw [inf_comm Hj Hi, ← hl] at e2
  have hdvd : l ∣ Hi.relIndex (Hj ⊓ F) := by
    have h : l ∣ Hi.relIndex (Hj ⊓ F) * Hj.relIndex F :=
      ⟨Hj.relIndex (Hi ⊓ F), by rw [e1, ← e2, mul_comm]⟩
    exact hcp.dvd_of_dvd_mul_right h
  have hle : Hi.relIndex (Hj ⊓ F) ≤ l :=
    Subgroup.relIndex_le_of_le_right inf_le_right hl0
  have hpos : Hi.relIndex (Hj ⊓ F) ≠ 0 :=
    Subgroup.index_ne_zero_of_finite (H := Hi.subgroupOf (Hj ⊓ F))
  have h5 : Hi.relIndex (Hj ⊓ F) = l :=
    le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd)
  let emb := Subgroup.quotientSubgroupOfEmbeddingOfLE Hi (inf_le_right : Hj ⊓ F ≤ F)
  have hbij : Function.Bijective emb := emb.injective.bijective_of_nat_card_le (by
    change Hi.relIndex F ≤ Hi.relIndex (Hj ⊓ F)
    rw [h5])
  rw [Set.disjoint_left]
  rintro δ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.1 hx
  obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.1 hy
  have hf : (P.reps j • b)⁻¹ * (P.reps i • a) ∈ F := QuotientGroup.eq.1 hxy
  obtain ⟨z, hz⟩ := hbij.2 (((⟨_, hf⟩ : F)) : F ⧸ Hi.subgroupOf F)
  induction z using QuotientGroup.induction_on with
  | H c =>
  rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq,
    Subgroup.mem_subgroupOf] at hz
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion] at hz
  have hcj : (c : G) ∈ Hj := c.2.1
  have hdis : Disjoint (P.reps i • (Hi : Set G)) (P.reps j • (Hj : Set G)) :=
    P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij
  refine Set.disjoint_left.1 hdis (?_ : P.reps j • b * (c : G) ∈ P.reps i • (Hi : Set G)) ?_
  · refine Set.mem_smul_set.2 ⟨a * ((c : G)⁻¹ * ((P.reps j • b)⁻¹ * (P.reps i • a)))⁻¹,
      Hi.mul_mem ha (Hi.inv_mem hz), ?_⟩
    simp only [smul_eq_mul]
    group
  · refine Set.mem_smul_set.2 ⟨b * c, Hj.mul_mem hb hcj, ?_⟩
    simp only [smul_eq_mul, mul_assoc]

/-- **Theorem 9'** (truncated index-sum criterion). `s` bounds `Σ_{λ∈S} 1/λ` over pairwise
non-coprime sets `S` of local indices. -/
theorem thm9_trunc [Group.IsSolvable (G ⧸ F)] (s : ℚ)
    (hs : ∀ S : Finset ℕ, (∀ l ∈ S, ∃ H : Subgroup G, ¬ F ≤ H ∧ H.relIndex F = l) →
      (∀ a ∈ S, ∀ b ∈ S, ¬ Nat.Coprime a b) → ∑ l ∈ S, (l : ℚ)⁻¹ ≤ s)
    (hlt : s * sigmaRatio F.index < 1)
    (hdist : ∀ i j, i ≠ j → (P.parts i).index ≠ (P.parts j).index) :
    ∀ i, F ≤ P.parts i := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  have hr : F.index ≠ 0 := F.index_ne_zero_of_finite
  have hrpos : 0 < F.index := Nat.pos_of_ne_zero hr
  have hrq : (0 : ℚ) < F.index := by exact_mod_cast hrpos
  set J := QuotientShadow.nonUniv P F with hJdef
  have hmemJ : ∀ j, j ∈ J ↔ ¬ F ≤ P.parts j := fun j => by
    simp [hJdef, QuotientShadow.nonUniv]
  set hd := SevenJoin.head P F with hhd
  set loc := SevenJoin.loc P F with hloc
  set Λ := J.image loc with hΛ
  set Ω : ℕ → Set (G ⧸ F) := fun l => ⋃ j ∈ J.filter (fun j => loc j = l),
    QuotientShadow.shadow P F j with hΩ
  set σr := sigmaRatio F.index with hσr
  have hσ : 0 ≤ σr := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _)
  have hs0 : 0 ≤ s := by simpa using hs ∅ (by simp) (by simp)
  -- (1) one local index at a time: Lemma H1 and Sun
  have h1 : ∀ l, ∑ j ∈ J.filter (fun j => loc j = l), ((hd j : ℕ) : ℚ)⁻¹ ≤
      σr * (((Ω l).ncard : ℚ) / F.index) := by
    intro l
    have hinj : Set.InjOn hd (J.filter (fun j => loc j = l) : Set κ) := by
      intro a ha b hb hab
      by_contra h
      apply hdist a b h
      rw [SevenJoin.index_eq_head_mul_loc P F a, SevenJoin.index_eq_head_mul_loc P F b]
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      change hd a * loc a = hd b * loc b
      rw [hab, ha', hb']
    have e : ∑ j ∈ J.filter (fun j => loc j = l), ((hd j : ℕ) : ℚ)⁻¹ =
        Wq ((J.filter (fun j => loc j = l)).image hd) := by
      rw [Wq, Finset.sum_image hinj]
    rw [e]
    have hsun := sun_count P F (J.filter (fun j => loc j = l))
    calc Wq ((J.filter (fun j => loc j = l)).image hd)
        ≤ Wq (upDiv F.index ((J.filter (fun j => loc j = l)).image hd)) :=
          Wq_mono fun h hh => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hh
            exact mem_upDiv_self hr hh (SevenJoin.head_dvd_index P F j)
      _ ≤ σr * piC F.index (upDiv F.index ((J.filter (fun j => loc j = l)).image hd)) :=
          harris_upDiv _ hrpos _ (upDiv_isUpDiv _ _)
      _ ≤ σr * (((Ω l).ncard : ℚ) / F.index) := by
          refine mul_le_mul_of_nonneg_left ?_ hσ
          rw [le_div_iff₀ hrq]
          linarith
  -- (2) ν ≤ (σ/r) Σ_λ |Ω_λ|/λ
  set ν := ∑ j ∈ J, ((P.parts j).index : ℚ)⁻¹ with hνdef
  have h2 : ν ≤ σr / F.index * ∑ l ∈ Λ, (l : ℚ)⁻¹ * (Ω l).ncard := by
    rw [hνdef, ← Finset.sum_fiberwise_of_maps_to (g := loc) (t := Λ)
      (fun j hj => Finset.mem_image_of_mem loc hj), Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have e : ∑ j ∈ J.filter (fun j => loc j = l), ((P.parts j).index : ℚ)⁻¹ =
        (l : ℚ)⁻¹ * ∑ j ∈ J.filter (fun j => loc j = l), ((hd j : ℕ) : ℚ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [SevenJoin.index_eq_head_mul_loc P F j]
      change ((hd j * loc j : ℕ) : ℚ)⁻¹ = _
      rw [(Finset.mem_filter.1 hj).2]
      push_cast
      rw [mul_inv, mul_comm]
    rw [e]
    calc (l : ℚ)⁻¹ * ∑ j ∈ J.filter (fun j => loc j = l), ((hd j : ℕ) : ℚ)⁻¹
        ≤ (l : ℚ)⁻¹ * (σr * (((Ω l).ncard : ℚ) / F.index)) :=
          mul_le_mul_of_nonneg_left (h1 l) (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = σr / F.index * ((l : ℚ)⁻¹ * (Ω l).ncard) := by ring
  -- (3) double counting over fibres
  set Ωall := ⋃ j ∈ J, QuotientShadow.shadow P F j with hΩall
  have h3 : ∑ l ∈ Λ, (l : ℚ)⁻¹ * (Ω l).ncard ≤ s * Ωall.ncard := by
    refine sum_inv_mul_ncard_le Λ Ω Ωall (fun l _ y hy => ?_) s fun y _ => ?_
    · obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 hy
      exact Set.mem_iUnion₂.2 ⟨j, (Finset.mem_filter.1 hj).1, hyj⟩
    · refine hs _ (fun l hl => ?_) fun a ha b hb hab => ?_
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
        exact ⟨P.parts j, (hmemJ j).1 hj, rfl⟩
      · obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (Finset.mem_filter.1 ha).2
        obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 (Finset.mem_filter.1 hb).2
        obtain ⟨hiJ, rfl⟩ := Finset.mem_filter.1 hi
        obtain ⟨hjJ, rfl⟩ := Finset.mem_filter.1 hj
        by_cases hij : i = j
        · subst hij
          rw [Nat.coprime_self] at hab
          exact (hmemJ i).1 hiJ (Subgroup.relIndex_eq_one.1 hab)
        · rw [K235.shadow_eq_img] at hyi hyj
          exact Set.disjoint_left.1 (fibre_sep_coprime P F hij hab) hyi hyj
  -- (4) |Ω*|/r ≤ ν
  have h4 := ncard_div_le_nu P F J fun j hj => (hmemJ j).1 hj
  -- (5) ν > 0
  have hνpos : 0 < ν := lt_of_lt_of_le
    (inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (P.parts i0).index_ne_zero_of_finite))
    (Finset.single_le_sum (f := fun j => ((P.parts j).index : ℚ)⁻¹)
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) ((hmemJ i0).2 hi0))
  have h5 : ν ≤ (s * σr) * ν := by
    calc ν ≤ σr / F.index * (s * Ωall.ncard) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (div_nonneg hσ hrq.le))
      _ = (s * σr) * ((Ωall.ncard : ℚ) / F.index) := by ring
      _ ≤ (s * σr) * ν := mul_le_mul_of_nonneg_left h4 (mul_nonneg hs0 hσ)
  nlinarith

/-- **Theorem 11** (product form). `r = r₀ m`, `r₀` is `{2,3,5}`-smooth, `gcd(m, 30) = 1`, all
local indices are `{2,3,5}`-smooth, and `(cU, cA, cB)` satisfy LSB on `Div(r₀)`. -/
theorem mixed_product [Group.IsSolvable (G ⧸ F)] (LA LB LC : Finset ℕ) (hLA : LA ⊆ {5})
    (hcop : ∀ l ∈ LB, Nat.Coprime 5 l)
    (hsm : ∀ l ∈ LA ∪ LB ∪ LC, l.primeFactors ⊆ {2, 3, 5})
    (hF : ∀ H : Subgroup G, ¬ F ≤ H → H.relIndex F ∈ LA ∪ LB ∪ LC)
    (r₀ m : ℕ) (hr : F.index = r₀ * m) (hr₀ : r₀.primeFactors ⊆ {2, 3, 5})
    (hm : Nat.Coprime m 30) (cU cA cB : ℚ) (hcU : 0 ≤ cU) (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hlsb : LSB r₀ LA LB LC cU cA cB)
    (hlt : sigmaRatio m * (cU + max cA cB) < 1)
    (hdist : ∀ i j, i ≠ j → (P.parts i).index ≠ (P.parts j).index) :
    ∀ i, F ≤ P.parts i := by
  have hr0 : r₀ * m ≠ 0 := hr ▸ F.index_ne_zero_of_finite
  have hr₀0 : r₀ ≠ 0 := left_ne_zero_of_mul hr0
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hr0
  have hrm : r₀.Coprime m := Nat.coprime_of_dvd fun p hp hpr hpm => by
    have h1 : p ∈ ({2, 3, 5} : Finset ℕ) := hr₀ (Nat.mem_primeFactors.2 ⟨hp, hpr, hr₀0⟩)
    have h30 : p ∣ 30 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl <;> norm_num
    have h1' : p ∣ Nat.gcd m 30 := Nat.dvd_gcd hpm h30
    rw [hm] at h1'
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1')
  have hcrit : Crit F.index LA LB LC := hr ▸ crit_of_lsb LA LB LC r₀ m
    (Nat.pos_of_ne_zero hr₀0) (Nat.pos_of_ne_zero hm0) hrm cU cA cB hcU hcA hcB hlsb hlt
  exact mixed_crit P F LA LB LC hLA hcop hF hcrit hdist

end Group

/-! ### Instances: F = A5 (indices 5, 6, 10, 12, 15, 20, 30, 60) -/

def A5A : Finset ℕ := {5}
def A5B : Finset ℕ := {6, 12}
def A5C : Finset ℕ := {10, 15, 20, 30, 60}

/-- The up-sets of `Div(r)`, as a finite list to check against. -/
def ups (r : ℕ) : Finset (Finset ℕ) :=
  r.divisors.powerset.filter fun D => ∀ d ∈ D, ∀ e ∈ r.divisors, d ∣ e → e ∈ D

theorem mem_ups {r : ℕ} {D : Finset ℕ} (h : IsUpDiv r D) : D ∈ ups r :=
  Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h.1, h.2⟩

/-- LSB reduces to a check over the finitely many up-sets of `Div(r₀)`. -/
theorem lsb_of_check (r₀ : ℕ) (LA LB LC : Finset ℕ) (cU cA cB : ℚ)
    (h : ∀ U ∈ ups r₀, ∀ A ∈ ups r₀, ∀ B ∈ ups r₀, A ⊆ U → B ⊆ U →
      Wq (shell LA LB LC A B U) ≤ cU * piC r₀ U + cA * piC r₀ A + cB * piC r₀ B) :
    LSB r₀ LA LB LC cU cA cB := fun A B U hA hB hU hAU hBU =>
  h U (mem_ups hU) A (mem_ups hA) B (mem_ups hB) hAU hBU

/-- LP certificates of `cS_A5.log` (`cU = α`, `cA = cB = β`), checked exactly. -/
theorem a5_lsb2 : LSB 2 A5A A5B A5C (71/200) (71/300) (71/300) := by
  apply lsb_of_check
  decide +kernel

theorem a5_lsb3 : LSB 3 A5A A5B A5C (23/72) (23/72) (23/72) := by
  apply lsb_of_check
  decide +kernel

theorem a5_lsb4 : LSB 4 A5A A5B A5C (151/360) (151/720) (151/720) := by
  apply lsb_of_check
  decide +kernel

theorem a5_lsb6 : LSB 6 A5A A5B A5C (263/720) (263/720) (263/720) := by
  apply lsb_of_check
  decide +kernel

theorem sigmaRatio_seven : sigmaRatio 7 = 8 / 7 := by
  decide +kernel

/-- Finite checks (`union.py`): max ratios 71/105, 46/63, 151/210, 263/315. -/
theorem a5_crit : ∀ r ∈ ({14, 21, 28, 42} : Finset ℕ), Crit r A5A A5B A5C := by
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact crit_of_lsb A5A A5B A5C 2 7 (by norm_num) (by norm_num) (by norm_num) _ _ _
      (by norm_num) (by norm_num) (by norm_num) a5_lsb2 (by rw [sigmaRatio_seven]; norm_num)
  · exact crit_of_lsb A5A A5B A5C 3 7 (by norm_num) (by norm_num) (by norm_num) _ _ _
      (by norm_num) (by norm_num) (by norm_num) a5_lsb3 (by rw [sigmaRatio_seven]; norm_num)
  · exact crit_of_lsb A5A A5B A5C 4 7 (by norm_num) (by norm_num) (by norm_num) _ _ _
      (by norm_num) (by norm_num) (by norm_num) a5_lsb4 (by rw [sigmaRatio_seven]; norm_num)
  · exact crit_of_lsb A5A A5B A5C 6 7 (by norm_num) (by norm_num) (by norm_num) _ _ _
      (by norm_num) (by norm_num) (by norm_num) a5_lsb6 (by rw [sigmaRatio_seven]; norm_num)

/-- `[G : F] ∈ {14, 21, 28, 42}` with `F` of A5 index type: every part contains `F`. -/
theorem a5_mixed {G : Type} [Group G] [Fintype G] {κ : Type} [Fintype κ]
    (P : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal] [Group.IsSolvable (G ⧸ F)]
    (hF : ∀ H : Subgroup G, ¬ F ≤ H → H.relIndex F ∈ A5A ∪ A5B ∪ A5C)
    (hr : F.index ∈ ({14, 21, 28, 42} : Finset ℕ))
    (hdist : ∀ i j, i ≠ j → (P.parts i).index ≠ (P.parts j).index) :
    ∀ i, F ≤ P.parts i :=
  mixed_crit P F A5A A5B A5C (by simp [A5A]) (by decide) hF (a5_crit _ hr) hdist

end Mixed

#print axioms Mixed.harris_div
#print axioms Mixed.harris_upDiv
#print axioms Mixed.sun_count
#print axioms Mixed.thm9_trunc
#print axioms Mixed.mixed_crit
#print axioms Mixed.crit_of_lsb
#print axioms Mixed.mixed_product
#print axioms Mixed.a5_crit
#print axioms Mixed.a5_mixed

/-! ## Theorem S (CORES.md): the shell theorem with an arbitrary class split

New. Generalises `K235.k235`:
* an arbitrary finite family of primes `q : ι → ℕ` (`|G|` is `q`-smooth);
* a finite set `Λ` of local indices with a class map `cls : ℕ → Option (Fin K)`
  (`none` = the generic class 0);
* shift sets `S0` (generic) and `Sk k`, covering every local index of their class;
* the linear shell bound `hLSB` and the fibre constant `γ` as hypotheses;
* the final inequality `Π · (c₀ + γ) ≤ 1` (equality allowed: strictness step).
`K235.k235` corresponds to `K = 2`, `S0 = {v10, v15}`, `Sk = ![{v5}, {v6}]`,
`c = (2/15; 1/10, 2/15)`, `γ = 2/15`; it is not re-derived here. For `K = 0` with the
product-chain constant, the LSB is the chain bound `ShellCore.W_iUnion_shift_add`; no row
instance is derived here. -/

namespace ShellGen

open Erdos274 Erdos274.ExpWeight Erdos274.DivisorWeight Erdos274.ApexCharging
open scoped ENNReal NNReal

/-- The shell `⋃_{s∈S0} (U + s) ∪ ⋃_k ⋃_{s∈Sk k} (E k + s)`. -/
def shellSet {ι : Type*} {K : ℕ} (S0 : Finset (ι → ℕ)) (Sk : Fin K → Finset (ι → ℕ))
    (U : Set (ι → ℕ)) (E : Fin K → Set (ι → ℕ)) : Set (ι → ℕ) :=
  (⋃ s ∈ S0, shift s U) ∪ ⋃ k, ⋃ s ∈ Sk k, shift s (E k)

section Fibre

variable {G : Type} [Group G] [Fintype G] {κ : Type} [Fintype κ]
  (P : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]

/-- **Fibre count** (CORES.md §3 step 5): with `Ω_k` the fibres met by non-universal parts of
class `k`, `Σ_k c_k |Ω_k| ≤ γ |T|`, where `γ` bounds `Σ_{k∈S} c_k` over class sets `S` with
pairwise non-coprime representatives in `Λ`. Uses Lemma FC (`Mixed.fibre_sep_coprime`). -/
theorem fibre_count {K : ℕ} (cls : ℕ → Option (Fin K)) (Λ : Finset ℕ)
    (hΛ : ∀ H : Subgroup G, ¬ F ≤ H → H.relIndex F ∈ Λ) (c : Fin K → ℝ≥0) (γ : ℝ≥0)
    (hγ : ∀ (S : Finset (Fin K)) (rep : Fin K → ℕ), (∀ k ∈ S, rep k ∈ Λ ∧ cls (rep k) = some k) →
      (∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ¬ Nat.Coprime (rep k) (rep k')) → ∑ k ∈ S, c k ≤ γ) :
    ∑ k, c k * (((⋃ j ∈ (QuotientShadow.nonUniv P F).filter
        (fun j ↦ cls (SevenJoin.loc P F j) = some k), QuotientShadow.shadow P F j).ncard : ℝ≥0)) ≤
      γ * (((⋃ j ∈ QuotientShadow.nonUniv P F, QuotientShadow.shadow P F j).ncard : ℝ≥0)) := by
  classical
  haveI : Fintype (G ⧸ F) := Fintype.ofFinite _
  set J := QuotientShadow.nonUniv P F with hJdef
  have hmemJ : ∀ j, j ∈ J ↔ ¬ F ≤ P.parts j := fun j ↦ by simp [hJdef, QuotientShadow.nonUniv]
  set Ω : Fin K → Set (G ⧸ F) := fun k ↦ ⋃ j ∈ J.filter
    (fun j ↦ cls (SevenJoin.loc P F j) = some k), QuotientShadow.shadow P F j with hΩ
  set T : Set (G ⧸ F) := ⋃ j ∈ J, QuotientShadow.shadow P F j with hT
  have hcard : ∀ X : Set (G ⧸ F), (X.ncard : ℝ≥0) = ∑ y, if y ∈ X then (1 : ℝ≥0) else 0 := by
    intro X
    rw [Set.ncard_eq_toFinset_card', ← Set.filter_mem_univ_eq_toFinset, Finset.card_filter]
    push_cast
    rfl
  -- pointwise bound on each fibre `y`
  have hpt : ∀ y : G ⧸ F, (∑ k, if y ∈ Ω k then c k else 0) ≤ if y ∈ T then γ else 0 := by
    intro y
    rw [← Finset.sum_filter]
    by_cases hyT : y ∈ T
    · rw [if_pos hyT]
      have hex : ∀ k ∈ Finset.univ.filter (fun k ↦ y ∈ Ω k), ∃ j, j ∈ J ∧
          cls (SevenJoin.loc P F j) = some k ∧ y ∈ QuotientShadow.shadow P F j := by
        intro k hk
        obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 (Finset.mem_filter.1 hk).2
        exact ⟨j, (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2, hyj⟩
      let rep : Fin K → ℕ := fun k ↦ if h : ∃ j, j ∈ J ∧ cls (SevenJoin.loc P F j) = some k ∧
          y ∈ QuotientShadow.shadow P F j then SevenJoin.loc P F h.choose else 0
      have hrep : ∀ k ∈ Finset.univ.filter (fun k ↦ y ∈ Ω k), ∃ j, j ∈ J ∧
          cls (SevenJoin.loc P F j) = some k ∧ y ∈ QuotientShadow.shadow P F j ∧
          rep k = SevenJoin.loc P F j := by
        intro k hk
        have h := hex k hk
        refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2, ?_⟩
        show (if h : _ then _ else _) = _
        rw [dif_pos h]
      refine hγ _ rep (fun k hk ↦ ?_) (fun k hk k' hk' hkk' ↦ ?_)
      · obtain ⟨j, hj, hcj, -, hrj⟩ := hrep k hk
        rw [hrj]
        exact ⟨hΛ _ ((hmemJ j).1 hj), hcj⟩
      · obtain ⟨j, hj, hcj, hyj, hrj⟩ := hrep k hk
        obtain ⟨j', hj', hcj', hyj', hrj'⟩ := hrep k' hk'
        rw [hrj, hrj']
        intro hcop
        have hjj : j ≠ j' := by
          rintro rfl
          rw [hcj] at hcj'
          exact hkk' (Option.some_injective _ hcj')
        have hdisj := Mixed.fibre_sep_coprime P F hjj hcop
        rw [← K235.shadow_eq_img, ← K235.shadow_eq_img] at hdisj
        exact Set.disjoint_left.1 hdisj hyj hyj'
    · rw [if_neg hyT]
      have hempty : Finset.univ.filter (fun k ↦ y ∈ Ω k) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun k _ hyk ↦ hyT ?_
        obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 hyk
        exact Set.mem_iUnion₂.2 ⟨j, (Finset.mem_filter.1 hj).1, hyj⟩
      rw [hempty, Finset.sum_empty]
  calc ∑ k, c k * ((Ω k).ncard : ℝ≥0)
      = ∑ k, ∑ y, (if y ∈ Ω k then c k else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hcard, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    _ = ∑ y, ∑ k, (if y ∈ Ω k then c k else 0) := Finset.sum_comm
    _ ≤ ∑ y, (if y ∈ T then γ else 0) := Finset.sum_le_sum fun y _ ↦ hpt y
    _ = γ * (T.ncard : ℝ≥0) := by
        rw [hcard, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp

end Fibre

/-- **Theorem S** (CORES.md §1). -/
theorem shell_general (G : Type) [Group G] [Fintype G] (F : Subgroup G) [F.Normal]
    (hQ : Group.IsSolvable (G ⧸ F))
    {ι : Type} [Fintype ι] (q : ι → ℕ) (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
    (hsm : Smooth q (Nat.card G))
    {K : ℕ} (cls : ℕ → Option (Fin K)) (Λ : Finset ℕ)
    (hΛ : ∀ H : Subgroup G, ¬ F ≤ H → H.relIndex F ∈ Λ)
    (S0 : Finset (ι → ℕ)) (Sk : Fin K → Finset (ι → ℕ))
    (hcov0 : ∀ l ∈ Λ, cls l = none → ∃ s ∈ S0, s ≤ vec q l)
    (hcovk : ∀ l ∈ Λ, ∀ k, cls l = some k → ∃ s ∈ Sk k, s ≤ vec q l)
    (c0 γ : ℝ≥0) (c : Fin K → ℝ≥0)
    (hLSB : ∀ (U : Set (ι → ℕ)) (E : Fin K → Set (ι → ℕ)), IsUpperSet U →
      (∀ k, IsUpperSet (E k)) → (∀ k, E k ⊆ U) →
      W (ratio q) (shellSet S0 Sk U E) ≤
        (c0 : ℝ≥0∞) * W (ratio q) U + ∑ k, (c k : ℝ≥0∞) * W (ratio q) (E k))
    (hγ : ∀ (S : Finset (Fin K)) (rep : Fin K → ℕ), (∀ k ∈ S, rep k ∈ Λ ∧ cls (rep k) = some k) →
      (∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ¬ Nat.Coprime (rep k) (rep k')) → ∑ k ∈ S, c k ≤ γ)
    (hfin : PiN q * (c0 + γ) ≤ 1)
    {κ : Type} [Fintype κ] (P : Group.ExactCovering G κ)
    (hdist : ∀ i j, i ≠ j → (P.parts i).index ≠ (P.parts j).index) :
    ∀ i, F ≤ P.parts i := by
  classical
  have := hQ
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  set J := QuotientShadow.nonUniv P F with hJdef
  have hmemJ : ∀ j, j ∈ J ↔ ¬ F ≤ P.parts j := fun j ↦ by simp [hJdef, QuotientShadow.nonUniv]
  have hi0J : i0 ∈ J := (hmemJ i0).2 hi0
  set n := Nat.card G with hndef
  set r := ratio q with hr
  set loc : κ → ℕ := SevenJoin.loc P F with hloc
  set hd : κ → ι → ℕ := fun j ↦ vec q (SevenJoin.head P F j) with hhd
  set l : κ → ι → ℕ := fun j ↦ vec q (loc j) with hl
  set Jk : Fin K → Finset κ := fun k ↦ J.filter (fun j ↦ cls (loc j) = some k) with hJk
  set U : Set (ι → ℕ) := up ((J.image hd : Finset _) : Set (ι → ℕ)) with hU
  set E : Fin K → Set (ι → ℕ) := fun k ↦ up (((Jk k).image hd : Finset _) : Set (ι → ℕ))
    with hE
  set Ksh := shellSet S0 Sk U E with hK
  have hsmm : ∀ m, m ∣ n → Smooth q m := fun m hm ↦ hsm.of_dvd hm
  have hlocn : ∀ j, loc j ∣ n := fun j ↦ SevenJoin.loc_dvd_card P F j
  have hloc0 : ∀ j, loc j ≠ 0 := fun j ↦ ((hsmm _ (hlocn j))).1
  have hlocΛ : ∀ j ∈ J, loc j ∈ Λ := fun j hj ↦ hΛ _ ((hmemJ j).1 hj)
  -- Step 1: every index vector lies in the shell
  have hmemU : ∀ j ∈ J, hd j ∈ U := fun j hj ↦
    mem_up_of_mem (Finset.mem_coe.2 (Finset.mem_image_of_mem hd hj))
  have hstep1 : ∀ j ∈ J, hd j + l j ∈ Ksh := by
    intro j hj
    rcases hc : cls (loc j) with _ | k
    · obtain ⟨s, hs, hsl⟩ := hcov0 _ (hlocΛ j hj) hc
      exact Or.inl (Set.mem_iUnion₂.2 ⟨s, hs, add_mem_shift_up (hmemU j hj) hsl⟩)
    · obtain ⟨s, hs, hsl⟩ := hcovk _ (hlocΛ j hj) k hc
      have hjk : j ∈ Jk k := Finset.mem_filter.2 ⟨hj, hc⟩
      exact Or.inr (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion₂.2 ⟨s, hs, add_mem_shift_up
        (mem_up_of_mem (Finset.mem_coe.2 (Finset.mem_image_of_mem hd hjk))) hsl⟩⟩)
  -- the shell is an upper set
  have hupper_shift : ∀ (s : ι → ℕ) (H : Set (ι → ℕ)), IsUpperSet (shift s (up H)) := by
    intro s H a b hab ha
    obtain ⟨h, hh, hle⟩ := mem_shift_up.1 ha
    exact mem_shift_up.2 ⟨h, hh, hle.trans hab⟩
  have hKup : IsUpperSet Ksh :=
    (isUpperSet_iUnion₂ fun s _ ↦ hupper_shift s _).union
      (isUpperSet_iUnion fun k ↦ isUpperSet_iUnion₂ fun s _ ↦ hupper_shift s _)
  -- Step 2: strictness, one extra point of the shell
  have hloc1 : loc i0 ≠ 1 := fun h ↦ hi0 (Subgroup.relIndex_eq_one.1 h)
  obtain ⟨istar, -⟩ : ∃ i, q i = (loc i0).minFac :=
    (hsmm _ (hlocn i0)).2 _ (Nat.mem_primeFactors.2
      ⟨Nat.minFac_prime hloc1, Nat.minFac_dvd _, hloc0 i0⟩)
  have hdist' : Set.InjOn (fun j ↦ (P.parts j).index) (J : Set κ) := fun a _ b _ hab ↦ by
    by_contra h
    exact hdist a b h hab
  have hinj : Set.InjOn (fun j ↦ hd j + l j) (J : Set κ) :=
    SevenJoin.injOn_vec_head_add_vec_loc P F hq hqi hsm hdist'
  have hwd : ∀ j, w r (hd j + l j) = ((((P.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    SevenJoin.w_vec_head_add_vec_loc P F hq hqi hsm
  set νN : ℝ≥0 := ∑ j ∈ J, ((P.parts j).index : ℝ≥0)⁻¹ with hνN
  have hνsum : ∑ j ∈ J, w r (hd j + l j) = (νN : ℝ≥0∞) := by
    rw [hνN, ENNReal.ofNNReal_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ hwd j
  set M := J.sup (fun j ↦ (hd j + l j) istar) + 1 with hM
  set x : ι → ℕ := hd i0 + l i0 + Pi.single istar M with hx
  have hxK : x ∈ Ksh := hKup le_self_add (hstep1 i0 hi0J)
  have hxV : ∀ j ∈ J, x ≠ hd j + l j := by
    intro j hj hxj
    have h1 : (hd j + l j) istar < M :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ (hd j + l j) istar) hj)
    have h2 : M ≤ x istar := by simp [hx]
    rw [hxj] at h2
    omega
  have hstrict : (νN : ℝ≥0∞) + w r x ≤ W r Ksh := by
    rw [← hνsum]
    exact ExpWeight.sum_add_weight_le_W_of_injOn J _ hinj x Ksh hxK hxV hstep1
  have hwx : w r x ≠ 0 := ExpWeight.w_ne_zero (DivisorWeight.ratio_ne_zero hq) x
  -- Step 3: the linear shell bound
  have hsubE : ∀ k, E k ⊆ U := fun k z ⟨g, hg, hgz⟩ ↦
    ⟨g, Finset.mem_coe.2 (Finset.image_subset_image (Finset.filter_subset _ _)
      (Finset.mem_coe.1 hg)), hgz⟩
  have hsh := hLSB U E (UpperSet.upper _) (fun k ↦ UpperSet.upper _) hsubE
  -- Step 4: Sun's bound in `G ⧸ F`
  have himg : ∀ T : Finset κ, (T.image (SevenJoin.head P F)).image (vec q) = T.image hd :=
    fun T ↦ by rw [Finset.image_image]; rfl
  have hSunU : W r U ≤ (PiN q : ℝ≥0∞) * νN := by
    rw [hU, ← himg]
    exact ShellCore.W_up_heads_nonUniv_le' P F hq hqi hsm
  set Ω : Fin K → Set (G ⧸ F) := fun k ↦ ⋃ j ∈ Jk k, QuotientShadow.shadow P F j with hΩ
  set a : Fin K → ℝ≥0 := fun k ↦ ((Ω k).ncard : ℝ≥0) / F.index with ha
  have hSunk : ∀ k, W r (E k) ≤ (PiN q : ℝ≥0∞) * (a k) := by
    intro k
    simp only [hE, ha, hΩ]
    rw [← himg]
    exact ShellCore.W_up_heads_family_le' P F hq hqi hsm (Jk k)
  -- Step 5: the fibre count
  set T : Set (G ⧸ F) := ⋃ j ∈ J, QuotientShadow.shadow P F j with hT
  have hfib : ∑ k, c k * ((Ω k).ncard : ℝ≥0) ≤ γ * (T.ncard : ℝ≥0) :=
    fibre_count P F cls Λ hΛ c γ hγ
  have hTν : (T.ncard : ℝ≥0) / F.index ≤ νN := by
    refine SevenJoin.ncard_div_le P F _ _
      (SevenJoin.card_mul_ncard_le_of_meet P F _ _ fun k δ hδ hδk ↦ ?_)
    obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.1 hδ
    exact (hmemJ k).2 (SevenJoin.not_le_of_meet P F ((hmemJ j).1 hj) hδj hδk)
  have hca : ∑ k, c k * a k ≤ γ * νN := by
    have e1 : ∑ k, c k * a k = (∑ k, c k * ((Ω k).ncard : ℝ≥0)) / F.index := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [ha, mul_div_assoc]
    rw [e1]
    calc (∑ k, c k * ((Ω k).ncard : ℝ≥0)) / F.index ≤ γ * (T.ncard : ℝ≥0) / F.index := by
          gcongr
      _ = γ * ((T.ncard : ℝ≥0) / F.index) := by rw [mul_div_assoc]
      _ ≤ γ * νN := by gcongr
  -- Step 6: contradiction
  have hfinal : ((c0 * (PiN q * νN) + ∑ k, c k * (PiN q * a k) : ℝ≥0) : ℝ≥0∞) ≤ νN := by
    rw [ENNReal.coe_le_coe]
    have e2 : ∑ k, c k * (PiN q * a k) = PiN q * ∑ k, c k * a k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    calc c0 * (PiN q * νN) + ∑ k, c k * (PiN q * a k)
        = PiN q * (c0 * νN + ∑ k, c k * a k) := by rw [e2]; ring
      _ ≤ PiN q * (c0 * νN + γ * νN) := by gcongr
      _ = PiN q * (c0 + γ) * νN := by ring
      _ ≤ 1 * νN := by gcongr
      _ = νN := one_mul _
  have hchain : W r Ksh ≤ ((c0 * (PiN q * νN) + ∑ k, c k * (PiN q * a k) : ℝ≥0) : ℝ≥0∞) := by
    refine hsh.trans ?_
    push_cast
    refine add_le_add (by gcongr) (Finset.sum_le_sum fun k _ ↦ ?_)
    gcongr
    exact hSunk k
  have hle : (νN : ℝ≥0∞) + w r x ≤ (νN : ℝ≥0∞) + 0 := by
    rw [add_zero]
    exact hstrict.trans (hchain.trans hfinal)
  exact hwx (le_antisymm (ENNReal.le_of_add_le_add_left ENNReal.coe_ne_top hle) zero_le)

/-- **Corollary S1** (one class, `K = 0`): `Π · c₀ ≤ 1` with the LSB for one up-set. -/
theorem shell_single (G : Type) [Group G] [Fintype G] (F : Subgroup G) [F.Normal]
    (hQ : Group.IsSolvable (G ⧸ F))
    {ι : Type} [Fintype ι] (q : ι → ℕ) (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
    (hsm : Smooth q (Nat.card G)) (Λ : Finset ℕ)
    (hΛ : ∀ H : Subgroup G, ¬ F ≤ H → H.relIndex F ∈ Λ)
    (S0 : Finset (ι → ℕ)) (hcov : ∀ l ∈ Λ, ∃ s ∈ S0, s ≤ vec q l) (c0 : ℝ≥0)
    (hLSB : ∀ U : Set (ι → ℕ), IsUpperSet U →
      W (ratio q) (⋃ s ∈ S0, shift s U) ≤ (c0 : ℝ≥0∞) * W (ratio q) U)
    (hfin : PiN q * c0 ≤ 1)
    {κ : Type} [Fintype κ] (P : Group.ExactCovering G κ)
    (hdist : ∀ i j, i ≠ j → (P.parts i).index ≠ (P.parts j).index) :
    ∀ i, F ≤ P.parts i :=
  shell_general G F hQ q hq hqi hsm (K := 0) (fun _ ↦ none) Λ hΛ S0 (fun k ↦ k.elim0)
    (fun l hl _ ↦ hcov l hl) (fun _ _ k ↦ k.elim0) c0 0 (fun k ↦ k.elim0)
    (fun U E hU _ _ ↦ by simpa [shellSet] using hLSB U hU)
    (fun S _ _ _ ↦ by simp [Finset.univ_eq_empty, Subsingleton.elim S ∅])
    (by simpa using hfin) P hdist

end ShellGen

#print axioms ShellGen.shell_general
#print axioms ShellGen.shell_single
