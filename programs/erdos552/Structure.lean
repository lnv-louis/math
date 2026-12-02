import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Erdos552

open SimpleGraph

private theorem common_neighbor_unique {V : Type*} {G : SimpleGraph V}
    (hfree : ¬ (cycleGraph 4).IsContained G) {u v a b : V}
    (huv : u ≠ v) (hua : G.Adj u a) (hva : G.Adj v a)
    (hub : G.Adj u b) (hvb : G.Adj v b) : a = b := by
  by_contra hab
  let f : Fin 4 → V := ![u, a, v, b]
  have huv' : v ≠ u := huv.symm
  have hab' : b ≠ a := Ne.symm hab
  have hua₀ : u ≠ a := hua.ne
  have hva₀ : v ≠ a := hva.ne
  have hub₀ : u ≠ b := hub.ne
  have hvb₀ : v ≠ b := hvb.ne
  have hua' : a ≠ u := hua.ne.symm
  have hva' : a ≠ v := hva.ne.symm
  have hub' : b ≠ u := hub.ne.symm
  have hvb' : b ≠ v := hvb.ne.symm
  apply hfree
  rw [isContained_iff_exists_le_comap]
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  · intro i j hij
    change G.Adj (f i) (f j)
    fin_cases i <;> fin_cases j <;>
      first
      | exact hua
      | exact hua.symm
      | exact hva
      | exact hva.symm
      | exact hub
      | exact hub.symm
      | exact hvb
      | exact hvb.symm
      | exfalso; revert hij; decide

section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def twoStep (v : V) : Finset V :=
  (G.neighborFinset v).biUnion fun w => (G.neighborFinset w).erase v

private theorem mem_twoStep {v x : V} :
    x ∈ twoStep G v ↔ ∃ w, G.Adj v w ∧ x ≠ v ∧ G.Adj w x := by
  simp only [twoStep, Finset.mem_biUnion, Finset.mem_erase, SimpleGraph.mem_neighborFinset]

private theorem twoStep_subset (v : V) :
    twoStep G v ⊆ Finset.univ.erase v := by
  intro x hx
  obtain ⟨_, _, hne, _⟩ := (mem_twoStep G).mp hx
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩

private theorem twoStep_card_lower (hfree : ¬ (cycleGraph 4).IsContained G)
    {d : ℕ} (hmin : ∀ w, d ≤ G.degree w) (v : V) :
    G.degree v * (d - 1) ≤ (twoStep G v).card := by
  have hdisj : (↑(G.neighborFinset v) : Set V).PairwiseDisjoint
      (fun w => (G.neighborFinset w).erase v) := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr ?_
    intro x hax hbx
    have hva := (G.mem_neighborFinset v a).mp ha
    have hvb := (G.mem_neighborFinset v b).mp hb
    obtain ⟨hxv, hxa⟩ := Finset.mem_erase.mp hax
    have hxb := (Finset.mem_erase.mp hbx).2
    exact hab (common_neighbor_unique hfree hxv.symm hva
      ((G.mem_neighborFinset a x).mp hxa).symm hvb ((G.mem_neighborFinset b x).mp hxb).symm)
  calc
    G.degree v * (d - 1) = ∑ _w ∈ G.neighborFinset v, (d - 1) := by
      simp [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ (twoStep G v).card := by
      rw [twoStep, Finset.card_biUnion hdisj]
      apply Finset.sum_le_sum
      intro w hw
      have hwv := ((G.mem_neighborFinset v w).mp hw).symm
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w v).mpr hwv),
        SimpleGraph.card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (hmin w) 1

private theorem mul_pred_add_self {d : ℕ} (hd : 0 < d) : d * (d - 1) + d = d * d := by
  calc
    d * (d - 1) + d = d * (d - 1) + d * 1 := by simp
    _ = d * d := by rw [← Nat.mul_add, Nat.sub_add_cancel hd]

/-- At order at most the square of the minimum-degree lower bound, every nonedge
in a four-cycle-free graph lies on a three-edge path. -/
theorem saturated_of_card_le_sq (hfree : ¬ (cycleGraph 4).IsContained G)
    {d : ℕ} (hd : 0 < d) (hmin : ∀ w, d ≤ G.degree w)
    (hN : Fintype.card V ≤ d * d) :
    ∀ u v, u ≠ v → ¬ G.Adj u v →
      ∃ a b, a ≠ v ∧ b ≠ u ∧ G.Adj u a ∧ G.Adj a b ∧ G.Adj b v := by
  intro u v _huv huv
  by_contra h
  have hdisj : Disjoint (twoStep G u) (G.neighborFinset v) := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hvb
    obtain ⟨a, hua, hbu, hab⟩ := (mem_twoStep G).mp hb
    have hav : a ≠ v := fun hav => huv (hav ▸ hua)
    exact h ⟨a, b, hav, hbu, hua, hab, ((G.mem_neighborFinset v b).mp hvb).symm⟩
  have hsub : twoStep G u ∪ G.neighborFinset v ⊆ Finset.univ.erase u := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact twoStep_subset G u hx
    · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hxu
      exact huv ((G.mem_neighborFinset v u).mp (hxu ▸ hx)).symm
  have hbound := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hbound
  have hlower := (Nat.mul_le_mul_right (d - 1) (hmin u)).trans
    (twoStep_card_lower G hfree hmin u)
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hprod := mul_pred_add_self hd
  have hdeg := hmin v
  omega

private theorem even_degree_of_twoStep_full (hfree : ¬ (cycleGraph 4).IsContained G)
    {v : V} (hfull : twoStep G v = Finset.univ.erase v) : Even (G.degree v) := by
  classical
  let H := G.induce (G.neighborSet v)
  have hH (x : G.neighborSet v) : H.degree x = 1 := by
    have hvx : G.Adj v x := x.property
    have hx : (x : V) ∈ twoStep G v := by
      rw [hfull]
      exact Finset.mem_erase.mpr ⟨hvx.ne.symm, Finset.mem_univ _⟩
    obtain ⟨w, hvw, _, hwx⟩ := (mem_twoStep G).mp hx
    let y : G.neighborSet v := ⟨w, hvw⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨y, ?_⟩
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro hxz
      have hxz' : G.Adj x z := hxz
      apply Subtype.ext
      exact common_neighbor_unique hfree hvx.ne z.property hxz' hvw hwx.symm
    · rintro rfl
      exact hwx.symm
  have hs := H.sum_degrees_eq_twice_card_edges
  have hcard : Fintype.card (G.neighborSet v) = G.degree v :=
    G.card_neighborSet_eq_degree v
  simp only [hH, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] at hs
  exact ⟨H.edgeFinset.card, by omega⟩

/-- At square order with a positive even root, a four-cycle-free graph
of minimum degree at least the root is regular. -/
theorem regular_of_card_sq_even (hfree : ¬ (cycleGraph 4).IsContained G)
    {d : ℕ} (hd : 0 < d) (heven : Even d) (hmin : ∀ w, d ≤ G.degree w)
    (hN : Fintype.card V = d * d) : ∀ v, G.degree v = d := by
  intro v
  have hlow := hmin v
  by_contra hne
  have hgt : d + 1 ≤ G.degree v := by omega
  have hcard := Finset.card_le_card (twoStep_subset G v)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hN] at hcard
  have htwo := twoStep_card_lower G hfree hmin v
  have hproduct : (d + 1) * (d - 1) + 1 = d * d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.sub_add_cancel hd, mul_pred_add_self hd]
  have hfull : twoStep G v = Finset.univ.erase v := by
    apply Finset.eq_of_subset_of_card_le (twoStep_subset G v)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hN]
    have hm := (Nat.mul_le_mul_right (d - 1) hgt).trans htwo
    omega
  have hdv := even_degree_of_twoStep_full G hfree hfull
  obtain ⟨k, hk⟩ := heven
  obtain ⟨m, hm⟩ := hdv
  have hgt' : d + 2 ≤ G.degree v := by omega
  have hmul := (Nat.mul_le_mul_right (d - 1) hgt').trans htwo
  rw [show d + 2 = d + 1 + 1 by omega, Nat.add_mul, Nat.one_mul] at hmul
  omega

end

end Erdos552
