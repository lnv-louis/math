module

public import FairTraversal.Paths

/-!
# From lists to walks of the Cayley graph

Conversion of Hamiltonian lists (and their left translates) to Hamiltonian walks of
`SimpleGraph.mulCayley S`, and the description of the edges of such a walk.
-/

@[expose] public section

namespace FairTraversal

open SimpleGraph

variable {G : Type*} [Group G]

/-- A step of a Hamiltonian list is an edge of the Cayley graph. -/
theorem mulCayley_adj_of_label {S : Set G} {x y : G} (hne : x ≠ y)
    (h : x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S) : (mulCayley S).Adj x y := by
  rw [mulCayley_adj']
  refine ⟨hne, ?_⟩
  rcases h with h | h
  · exact ⟨_, h, Or.inl (by group)⟩
  · exact ⟨_, h, Or.inr (by group)⟩

/-- Every edge of the Cayley graph is `s(x, x * s)` for some `s ∈ S`, `s ≠ 1`. -/
theorem exists_of_mem_edgeSet_mulCayley {S : Set G} {e : Sym2 G} (he : e ∈ (mulCayley S).edgeSet) :
    ∃ x s, s ∈ S ∧ s ≠ 1 ∧ e = s(x, x * s) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, mulCayley_adj'] at he
    obtain ⟨hne, g, hg, h | h⟩ := he
    · refine ⟨x, g, hg, ?_, by rw [h]⟩
      rintro rfl
      exact hne (by simpa using h)
    · refine ⟨y, g, hg, ?_, by rw [h, Sym2.eq_swap]⟩
      rintro rfl
      exact hne (by rw [mul_one] at h; exact h)

/-- The left translate `g * l` of a Hamiltonian list of `G` is the support of a Hamiltonian walk. -/
theorem IsHamList.exists_walk_translate [DecidableEq G] {S : Set G} {l : List G} (hl : IsHamList S ⊤ l) (g : G) :
    ∃ (a b : G) (P : (mulCayley S).Walk a b), P.IsHamiltonian ∧ P.support = l.map (g * ·) := by
  set L := l.map (g * ·) with hL
  have hne : L ≠ [] := by simpa [hL] using hl.ne_nil
  have hnodup : L.Nodup := hl.2.1.map (mul_right_injective g)
  have hchain : L.IsChain (mulCayley S).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < l.length := by simpa [hL] using hi
    have hlab := (List.isChain_iff_getElem.mp hl.2.2.2) i hi'
    have hne' : l[i] ≠ l[i + 1] := fun h => by
      have := (List.Nodup.getElem_inj_iff hl.2.1).mp h
      omega
    simp only [hL, List.getElem_map]
    exact mulCayley_adj_of_label (fun h => hne' (mul_left_cancel h))
      (by simpa [mul_assoc] using hlab)
  refine ⟨_, _, Walk.ofSupport _ hne hchain, ?_, Walk.support_ofSupport ..⟩
  apply (Walk.IsPath.isHamiltonian_iff _).mpr
  · intro x
    rw [Walk.support_ofSupport]
    exact List.mem_map.mpr ⟨g⁻¹ * x, (hl.2.2.1 _).2 (Subgroup.mem_top _), by simp⟩
  · rw [Walk.isPath_def, Walk.support_ofSupport]
    exact hnodup

/-- The edges of a walk are the consecutive pairs of its support. -/
theorem walk_edges_eq_zip_support {V : Type*} {Γ : SimpleGraph V} {a b : V} (P : Γ.Walk a b) :
    P.edges = (P.support.zip P.support.tail).map fun xy => s(xy.1, xy.2) := by
  induction P with
  | nil => simp
  | @cons u v w h p ih =>
    obtain ⟨t, ht⟩ : ∃ t, p.support = v :: t := ⟨_, p.cons_tail_support.symm⟩
    rw [Walk.edges_cons, ih, Walk.support_cons, List.tail_cons, ht]
    simp

open scoped Classical in
private theorem labelCount_single_cons_cons (s a b : G) (l : List G) :
    labelCount {s} (a :: b :: l) =
      labelCount {s} (b :: l) + if a⁻¹ * b = s ∨ b⁻¹ * a = s then 1 else 0 := by
  simp [labelCount, List.countP_cons]

omit [Group G] in
private theorem mem_of_mem_zipEdges {u v : G} {L : List G}
    (h : s(u, v) ∈ (L.zip L.tail).map fun xy => s(xy.1, xy.2)) : u ∈ L := by
  obtain ⟨⟨p, q⟩, hpq, he⟩ := List.mem_map.mp h
  have hmem := List.of_mem_zip hpq
  rcases Sym2.eq_iff.mp he with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact hmem.1
  · exact List.mem_of_mem_tail hmem.2

open scoped Classical in
/-- The count of `card_translates_containing_edge` for any duplicate-free list, when `s` is not an
involution. -/
private theorem card_translates_aux [Fintype G] (x s : G) (hss : s * s ≠ 1) (l : List G)
    (hl : l.Nodup) :
    (Finset.univ.filter fun g : G =>
      s(x, x * s) ∈ ((l.map (g * ·)).zip (l.map (g * ·)).tail).map fun xy => s(xy.1, xy.2)).card =
      labelCount {s} l := by
  induction l with
  | nil => simp [labelCount]
  | cons a l ih =>
    cases l with
    | nil => simp [labelCount]
    | cons b l =>
      have hA : ∀ g : G, s(x, x * s) = s(g * a, g * b) ↔
          (g = x * a⁻¹ ∧ a⁻¹ * b = s) ∨ (g = x * b⁻¹ ∧ b⁻¹ * a = s) := by
        intro g
        rw [Sym2.eq_iff]
        refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · rintro ⟨rfl, h⟩
          have hb : b = a * s := by simpa [mul_assoc] using h.symm
          subst hb
          constructor <;> group
        · rintro ⟨rfl, rfl⟩
          constructor <;> group
        · rintro ⟨rfl, h⟩
          have hb : a = b * s := by simpa [mul_assoc] using h.symm
          subst hb
          constructor <;> group
        · rintro ⟨rfl, rfl⟩
          constructor <;> group
      have ih' := ih hl.of_cons
      have hdisj : ∀ g : G, s(x, x * s) = s(g * a, g * b) →
          ¬ s(x, x * s) ∈ (((b :: l).map (g * ·)).zip ((b :: l).map (g * ·)).tail).map
            fun xy => s(xy.1, xy.2) := by
        intro g h1 h2
        rw [h1] at h2
        obtain ⟨c, hc, hca⟩ := List.mem_map.mp (mem_of_mem_zipEdges h2)
        have hca' : c = a := mul_left_cancel hca
        exact (List.nodup_cons.mp hl).1 (hca' ▸ hc)
      have hfilter : (Finset.univ.filter fun g : G =>
          s(x, x * s) ∈ (((a :: b :: l).map (g * ·)).zip ((a :: b :: l).map (g * ·)).tail).map
            fun xy => s(xy.1, xy.2)) =
          (Finset.univ.filter fun g : G => s(x, x * s) = s(g * a, g * b)) ∪
            (Finset.univ.filter fun g : G =>
              s(x, x * s) ∈ (((b :: l).map (g * ·)).zip ((b :: l).map (g * ·)).tail).map
                fun xy => s(xy.1, xy.2)) := by
        ext g
        simp only [List.map_cons, List.tail_cons, List.zip_cons_cons, List.mem_cons,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rw [hfilter, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun g _ => hdisj g),
        ih', labelCount_single_cons_cons, add_comm]
      congr 1
      by_cases c1 : a⁻¹ * b = s
      · have c2 : b⁻¹ * a ≠ s := by
          intro c2
          refine hss ?_
          nth_rewrite 1 [← c1]
          rw [← c2]
          group
        rw [ite_eq_left (Or.inl c1)]
        exact Finset.card_eq_one.mpr ⟨x * a⁻¹, by ext g; simp [hA, c1, c2]⟩
      · by_cases c2 : b⁻¹ * a = s
        · rw [ite_eq_left (Or.inr c2)]
          exact Finset.card_eq_one.mpr ⟨x * b⁻¹, by ext g; simp [hA, c1, c2]⟩
        · rw [ite_eq_right (by tauto)]
          exact Finset.card_eq_zero.mpr (by ext g; simp [hA, c1, c2])

open scoped Classical in
/-- Regularity of left translation on a colour class (paper, Section 2.1): in a group of odd order,
the number of left translates `g * l` of a Hamiltonian list `l` that contain the edge
`{x, x * s}` is the number of steps of `l` of colour `s`. -/
theorem card_translates_containing_edge [Fintype G] (hodd : Odd (Nat.card G)) {S : Set G}
    {l : List G} (hl : IsHamList S ⊤ l) (x s : G) (hs : s ≠ 1) :
    (Finset.univ.filter fun g : G =>
      s(x, x * s) ∈ ((l.map (g * ·)).zip (l.map (g * ·)).tail).map fun xy => s(xy.1, xy.2)).card =
      labelCount {s} l := by
  refine card_translates_aux x s (fun hss => hs ?_) l hl.2.1
  obtain ⟨k, hk⟩ := hodd
  have h := pow_card_eq_one' (G := G) (x := s)
  rw [hk, pow_succ, pow_mul, pow_two, hss, one_pow, one_mul] at h
  exact h

end FairTraversal
