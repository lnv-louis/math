import Mathlib

/-!
# Mixing fair traversals of spanning subgraphs

If finitely many subgraphs of `G` have fair traversals and every edge of `G` lies in
the same positive number of them, then `G` has a fair traversal.
-/

namespace Gillibert

open Finset

variable {V : Type*} [DecidableEq V]

/-- A path in `G`, with its endpoints. -/
abbrev Path (G : SimpleGraph V) := Σ u v : V, G.Walk u v

/-- The number of uses of `e` in a multiset of paths. -/
def edgeUses {G : SimpleGraph V} (F : Multiset (Path G)) (e : Sym2 V) : ℕ :=
  (F.map fun p => p.2.2.edges.count e).sum

/-- A nonempty multiset of Hamiltonian paths using every edge equally, and positively, often. -/
def HasFairTraversal (G : SimpleGraph V) : Prop :=
  ∃ F : Multiset (Path G), F ≠ 0 ∧ (∀ p ∈ F, p.2.2.IsHamiltonian) ∧
    ∃ c, 0 < c ∧ ∀ e ∈ G.edgeSet, edgeUses F e = c

/-- Transport a path along `H ≤ G`. -/
def Path.mapLe {H G : SimpleGraph V} (h : H ≤ G) (p : Path H) : Path G :=
  ⟨p.1, p.2.1, p.2.2.mapLe h⟩

theorem edgeUses_map {H G : SimpleGraph V} (h : H ≤ G) (F : Multiset (Path H)) (e : Sym2 V) :
    edgeUses (F.map (Path.mapLe h)) e = edgeUses F e := by
  simp [edgeUses, Path.mapLe, Multiset.map_map]

theorem edgeUses_eq_zero {H : SimpleGraph V} (F : Multiset (Path H)) {e : Sym2 V}
    (he : e ∉ H.edgeSet) : edgeUses F e = 0 := by
  refine Multiset.sum_eq_zero fun n hn => ?_
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hn
  exact List.count_eq_zero.mpr fun hp => he (p.2.2.edges_subset_edgeSet hp)

theorem edgeUses_add {G : SimpleGraph V} (F F' : Multiset (Path G)) (e : Sym2 V) :
    edgeUses (F + F') e = edgeUses F e + edgeUses F' e := by
  simp [edgeUses]

theorem edgeUses_nsmul {G : SimpleGraph V} (k : ℕ) (F : Multiset (Path G)) (e : Sym2 V) :
    edgeUses (k • F) e = k * edgeUses F e := by
  simp [edgeUses, Multiset.map_nsmul, Multiset.sum_nsmul]

theorem edgeUses_sum {ι : Type*} {G : SimpleGraph V} (s : Finset ι)
    (F : ι → Multiset (Path G)) (e : Sym2 V) :
    edgeUses (∑ i ∈ s, F i) e = ∑ i ∈ s, edgeUses (F i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [edgeUses]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, edgeUses_add, ih]

open scoped Classical in
/-- The mixing lemma: subgraphs covering every edge equally often combine their fair
traversals. -/
theorem hasFairTraversal_of_cover {ι : Type*} {G : SimpleGraph V} (s : Finset ι) (hs : s.Nonempty)
    (H : ι → SimpleGraph V)
    (hle : ∀ i ∈ s, H i ≤ G) (hfair : ∀ i ∈ s, HasFairTraversal (H i)) (m : ℕ) (hm : 0 < m)
    (hcover : ∀ e ∈ G.edgeSet, #{i ∈ s | e ∈ (H i).edgeSet} = m) :
    HasFairTraversal G := by
  classical
  choose! F hF0 hFham c hc hFc using hfair
  set P := ∏ i ∈ s, c i
  have hP : 0 < P := prod_pos hc
  have hdvd : ∀ i ∈ s, c i ∣ P := fun i hi => dvd_prod_of_mem c hi
  let T : Multiset (Path G) := ∑ i ∈ s,
    if hi : i ∈ s then (P / c i) • (F i).map (Path.mapLe (hle i hi)) else 0
  have huses : ∀ e ∈ G.edgeSet, edgeUses T e = P * m := by
    intro e he
    rw [edgeUses_sum, ← hcover e he, card_eq_sum_ones, mul_sum, sum_filter]
    refine sum_congr rfl fun i hi => ?_
    rw [dif_pos hi, edgeUses_nsmul, edgeUses_map]
    split_ifs with hei
    · rw [hFc i hi e hei, Nat.div_mul_cancel (hdvd i hi), mul_one]
    · rw [edgeUses_eq_zero _ hei, mul_zero]
  obtain ⟨j, hj⟩ := hs
  refine ⟨T, ?_, ?_, P * m, Nat.mul_pos hP hm, huses⟩
  · obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero (hF0 j hj)
    have hpos : 0 < P / c j := Nat.div_pos (Nat.le_of_dvd hP (hdvd j hj)) (hc j hj)
    have hmem : Path.mapLe (hle j hj) q ∈ T := by
      refine Multiset.mem_sum.mpr ⟨j, hj, ?_⟩
      rw [dif_pos hj]
      exact Multiset.mem_nsmul.mpr ⟨hpos.ne', Multiset.mem_map_of_mem _ hq⟩
    intro h
    rw [h] at hmem
    simp at hmem
  · intro p hp
    obtain ⟨i, hi, hpi⟩ := Multiset.mem_sum.mp hp
    rw [dif_pos hi] at hpi
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_nsmul hpi)
    intro a
    simpa [Path.mapLe, SimpleGraph.Walk.support_mapLe_eq_support] using hFham i hi q hq a

end Gillibert
