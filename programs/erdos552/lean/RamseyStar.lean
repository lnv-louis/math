import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Sqrt

namespace Erdos552

open SimpleGraph
open scoped Classical

/-- Inequalities between consecutive vertices follow from irreflexivity. -/
def HasC4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

/-- A not necessarily induced copy of a star with n leaves. -/
def HasStar {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ v : V, ∃ leaves : Finset V, leaves.card = n ∧ ∀ w ∈ leaves, G.Adj v w

theorem hasStar_iff_exists_degree_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (n : ℕ) :
    HasStar G n ↔ ∃ v, n ≤ G.degree v := by
  classical
  constructor
  · rintro ⟨v, leaves, rfl, h⟩
    exact ⟨v, Finset.card_le_card (fun w hw => (G.mem_neighborFinset v w).mpr (h w hw))⟩
  · rintro ⟨v, h⟩
    obtain ⟨leaves, hs, hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨v, leaves, hc, fun w hw => (G.mem_neighborFinset v w).mp (hs hw)⟩

theorem no_star_compl_iff {N n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin N)) :
    ¬ HasStar Gᶜ n ↔ ∀ v, N - n ≤ G.degree v := by
  classical
  rw [hasStar_iff_exists_degree_ge, not_exists]
  apply forall_congr'
  intro v
  rw [G.degree_compl, Fintype.card_fin]
  omega

def Forces (n N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), HasC4 G ∨ HasStar Gᶜ n

theorem forces_mono {n N M : ℕ} (hNM : N ≤ M) (h : Forces n N) : Forces n M := by
  classical
  intro G
  let f := Fin.castLEEmb hNM
  rcases h (G.comap f) with ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ |
      ⟨v, leaves, hcard, hleaves⟩
  · exact Or.inl ⟨f a, f b, f c, f d, fun e => hac (f.injective e),
      fun e => hbd (f.injective e), hab, hbc, hcd, hda⟩
  · refine Or.inr ⟨f v, leaves.map f, by simpa using hcard, ?_⟩
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hne, hnG⟩ := (SimpleGraph.compl_adj (G.comap f) v u).mp (hleaves u hu)
    exact (G.compl_adj (f v) (f u)).mpr ⟨fun e => hne (f.injective e), hnG⟩

private theorem common_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : ¬ HasC4 G) {a c : V} (hac : a ≠ c) :
    (G.neighborFinset a ∩ G.neighborFinset c).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro b hb d hd
  by_contra hbd
  obtain ⟨hab, hcb⟩ := Finset.mem_inter.mp hb
  obtain ⟨had, hcd⟩ := Finset.mem_inter.mp hd
  exact h ⟨a, b, c, d, hac, hbd, (G.mem_neighborFinset a b).mp hab,
    G.symm ((G.mem_neighborFinset c b).mp hcb), (G.mem_neighborFinset c d).mp hcd,
    G.symm ((G.mem_neighborFinset a d).mp had)⟩

theorem forces_exists {n : ℕ} (hn : 0 < n) : ∃ N, Forces n N := by
  classical
  let N := 2 * n + 2
  refine ⟨N, fun G => ?_⟩
  by_contra h
  push_neg at h
  have hdeg := (no_star_compl_iff hn G).mp h.2
  let a : Fin N := ⟨0, by dsimp [N]; omega⟩
  let c : Fin N := ⟨1, by dsimp [N]; omega⟩
  have hac : a ≠ c := by
    intro h
    have e := congrArg Fin.val h
    simp [a, c] at e
  have hi := common_card_le_one G h.1 hac
  have hu := Finset.card_le_univ (G.neighborFinset a ∪ G.neighborFinset c)
  rw [Fintype.card_fin] at hu
  have hs := Finset.card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset c)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hs
  have ha := hdeg a
  have hc := hdeg c
  dsimp [N] at hu ha hc
  omega

/-- The least order forcing a four-cycle or a complement star. -/
noncomputable def ramseyC4Star (n : ℕ) (hn : 0 < n) : ℕ := by
  classical
  exact Nat.find (forces_exists hn)

theorem ramseyC4Star_gt_iff {N n : ℕ} (hn : 0 < n) :
    N < ramseyC4Star n hn ↔
      ∃ G : SimpleGraph (Fin N), ¬ HasC4 G ∧ ∀ v, N - n ≤ G.degree v := by
  classical
  have hForces : ramseyC4Star n hn ≤ N ↔ Forces n N := by
    constructor
    · intro h
      exact forces_mono h (Nat.find_spec (forces_exists hn))
    · intro h
      exact Nat.find_min' (forces_exists hn) h
  rw [← not_le, hForces]
  simp only [Forces, not_forall, not_or, no_star_compl_iff hn]

/-- Passing to the preceding order costs at most one in the degree bound. -/
theorem exists_previous_order {N d : ℕ} (hd : d ≤ N)
    (h : ∃ G : SimpleGraph (Fin (N + 1)), ¬ HasC4 G ∧ ∀ v, d ≤ G.degree v) :
    ∃ G : SimpleGraph (Fin N), ¬ HasC4 G ∧ ∀ v, d - 1 ≤ G.degree v := by
  have hn : 0 < N + 1 - d := by omega
  have heq : N + 1 - (N + 1 - d) = d := by omega
  have hR := (ramseyC4Star_gt_iff hn).mpr (show
      ∃ G : SimpleGraph (Fin (N + 1)), ¬ HasC4 G ∧
        ∀ v, N + 1 - (N + 1 - d) ≤ G.degree v by rwa [heq])
  have hsmall := (ramseyC4Star_gt_iff hn).mp (Nat.lt_trans (Nat.lt_succ_self N) hR)
  have heq' : N - (N + 1 - d) = d - 1 := by omega
  rwa [heq'] at hsmall

/-- From any starting index the rounded orders skip at most one integer at a time. -/
theorem exists_rounded_order {start N C : ℕ} (hstart : start + start.sqrt ≤ N + C) :
    ∃ n, start ≤ n ∧ N ≤ n + n.sqrt - C ∧ n + n.sqrt - C ≤ N + 1 := by
  have hex : ∃ n, start ≤ n ∧ N + C ≤ n + n.sqrt :=
    ⟨N + C, by omega, by omega⟩
  let n := Nat.find hex
  have hn : start ≤ n ∧ N + C ≤ n + n.sqrt := Nat.find_spec hex
  refine ⟨n, hn.1, by omega, ?_⟩
  by_cases hnstart : n = start
  · rw [hnstart]
    omega
  · have hprev : ¬ (start ≤ n - 1 ∧ N + C ≤ n - 1 + (n - 1).sqrt) :=
      Nat.find_min hex (show n - 1 < n by omega)
    have hh := Nat.sqrt_succ_le_succ_sqrt (n - 1)
    have heq : (n - 1).succ = n := by omega
    rw [heq] at hh
    omega

end Erdos552
