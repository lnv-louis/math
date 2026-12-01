module

public import FairTraversal.Cayley

/-!
# The averaging lemma (paper, Lemma 2.1)

A weighted family of Hamiltonian lists whose weighted colour counts are all equal gives a fair
traversal of the Cayley graph, by taking all left translates.

Leaves of this file: `hasFairTraversal_of_fintype_family` (reindexing a `Fintype`-indexed family
by `Fin r`) and `exists_nat_weights` (clearing denominators). The two averaging theorems are
proved from them and from the leaves of `Cayley.lean`.
-/

@[expose] public section

namespace FairTraversal

open SimpleGraph

/-- A fair family indexed by a nonempty `Fintype` gives a fair traversal (reindex by `Fin r`;
cf. `fair_of_family` in `DihedralTraversal.lean` of the `lnv-louis/math` repository). -/
theorem hasFairTraversal_of_fintype_family {V : Type} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} {I : Type*} [Fintype I] [Nonempty I] (a b : I → V)
    (P : ∀ i, Γ.Walk (a i) (b i)) (hP : ∀ i, (P i).IsHamiltonian) (k : ℕ) (hk : 0 < k)
    (h : ∀ e ∈ Γ.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k) :
    HasFairTraversal Γ := by
  obtain ⟨f⟩ : Nonempty (Fin (Fintype.card I) ≃ I) := ⟨(Fintype.equivFin I).symm⟩
  refine ⟨Fintype.card I, fun i => (a (f i), b (f i)), fun i => P (f i), k, Fintype.card_pos, hk,
    fun i => hP (f i), fun e he => ?_⟩
  rw [← h e he]
  exact Finset.card_bij (fun i _ => f i) (fun i hi => by simpa using hi)
    (fun _ _ _ _ h => f.injective h) fun i hi => by
      obtain ⟨j, rfl⟩ := f.surjective i
      exact ⟨j, by simpa using hi, rfl⟩

/-- Clearing denominators of finitely many nonnegative rationals. -/
theorem exists_nat_weights {κ : Type*} [Fintype κ] (w : κ → ℚ) (hw : ∀ k, 0 ≤ w k) :
    ∃ D : ℕ, 0 < D ∧ ∃ n : κ → ℕ, ∀ k, (n k : ℚ) = D * w k := by
  classical
  refine ⟨∏ k, (w k).den, Finset.prod_pos fun k _ => (w k).den_pos,
    fun k => (∏ j ∈ Finset.univ.erase k, (w j).den) * (w k).num.toNat, fun k => ?_⟩
  have hnum : (((w k).num.toNat : ℤ)) = (w k).num :=
    Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hw k))
  have h1 : (((w k).num.toNat : ℕ) : ℚ) = (w k).den * w k :=
    calc (((w k).num.toNat : ℕ) : ℚ) = (((w k).num.toNat : ℤ) : ℚ) := (Int.cast_natCast _).symm
      _ = ((w k).num : ℚ) := by rw [hnum]
      _ = (w k).den * w k := by rw [mul_comm, Rat.mul_den_eq_num]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  push_cast
  rw [h1]
  ring

variable {G : Type} [Group G]

/-- **Averaging** (paper, Lemma 2.1), with natural weights. `labelCount {s}` counts the steps of
colour `{s, s⁻¹}`. The common weighted count `t` must be positive; for the trivial group there is
no colour and `t = 1` works. -/
theorem hasFairTraversal_of_weighted_paths [Fintype G] [DecidableEq G] (hodd : Odd (Nat.card G))
    (S : Set G) {κ : Type} [Fintype κ] (path : κ → List G) (hpath : ∀ k, IsHamList S ⊤ (path k))
    (w : κ → ℕ) (hw : ∃ k, 0 < w k) (t : ℕ) (ht : 0 < t)
    (hbal : ∀ s ∈ S, s ≠ 1 → ∑ k, w k * labelCount {s} (path k) = t) :
    HasFairTraversal (mulCayley S) := by
  classical
  choose a b P hPham hPsupp using
    fun i : (Σ k : κ, Fin (w k) × G) => (hpath i.1).exists_walk_translate i.2.2
  obtain ⟨k₀, hk₀⟩ := hw
  have : Nonempty (Σ k : κ, Fin (w k) × G) := ⟨⟨k₀, ⟨0, hk₀⟩, 1⟩⟩
  refine hasFairTraversal_of_fintype_family a b P hPham t ht fun e he => ?_
  obtain ⟨x, s, hs, hs1, rfl⟩ := exists_of_mem_edgeSet_mulCayley he
  rw [← hbal s hs hs1, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  have key : ∀ j : Fin (w k),
      (∑ g : G, if s(x, x * s) ∈ (P ⟨k, (j, g)⟩).edges then 1 else 0) =
        labelCount {s} (path k) := by
    intro j
    rw [← Finset.card_filter, ← card_translates_containing_edge hodd (hpath k) x s hs1]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [walk_edges_eq_zip_support, hPsupp]
  simp [key]

/-- **Averaging** with nonnegative rational weights summing to `1` (paper, Lemma 2.1 as stated). -/
theorem hasFairTraversal_of_rat_weighted_paths [Fintype G] [DecidableEq G]
    (hodd : Odd (Nat.card G)) (S : Set G) {κ : Type} [Fintype κ] (path : κ → List G)
    (hpath : ∀ k, IsHamList S ⊤ (path k)) (w : κ → ℚ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (t : ℚ) (ht : 0 < t)
    (hbal : ∀ s ∈ S, s ≠ 1 → ∑ k, w k * (labelCount {s} (path k) : ℚ) = t) :
    HasFairTraversal (mulCayley S) := by
  obtain ⟨D, hD, n, hn⟩ := exists_nat_weights w hw
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hn_pos : ∃ k, 0 < n k := by
    by_contra hcon
    have hz : ∀ k, w k = 0 := fun k => by
      have h0 : n k = 0 := by
        by_contra h
        exact hcon ⟨k, Nat.pos_of_ne_zero h⟩
      have h1 := hn k
      rw [h0, Nat.cast_zero] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 hDq.ne'
      · exact h2
    simp [hz] at hsum
  have hcast : ∀ s ∈ S, s ≠ 1 →
      ((∑ k, n k * labelCount {s} (path k) : ℕ) : ℚ) = D * t := by
    intro s hs hs1
    rw [← hbal s hs hs1, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [hn k, mul_assoc]
  by_cases hS : ∃ s ∈ S, s ≠ 1
  · obtain ⟨s₀, hs₀, hs₀1⟩ := hS
    refine hasFairTraversal_of_weighted_paths hodd S path hpath n hn_pos
      (∑ k, n k * labelCount {s₀} (path k)) ?_ fun s hs hs1 => ?_
    · have h : (0 : ℚ) < ((∑ k, n k * labelCount {s₀} (path k) : ℕ) : ℚ) := by
        rw [hcast s₀ hs₀ hs₀1]
        exact mul_pos hDq ht
      exact_mod_cast h
    · have h := (hcast s hs hs1).trans (hcast s₀ hs₀ hs₀1).symm
      exact_mod_cast h
  · exact hasFairTraversal_of_weighted_paths hodd S path hpath n hn_pos 1 one_pos
      fun s hs hs1 => absurd ⟨s, hs, hs1⟩ hS

end FairTraversal
