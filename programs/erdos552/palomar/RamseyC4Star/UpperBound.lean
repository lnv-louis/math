module

public import RamseyC4Star.Basic

public section

/-!
# Upper bound: `R(C₄, K_{1,m²+2}) ≤ m² + m + 3` for even `m ≥ 4`

This is a special case of Boza, arXiv:2409.12770v1, Theorem 5 (his Proposition 12
is the case `m = 10`). The proof:

1. If some vertex has degree at most `m`, its non-neighbours give the star in the
   complement.
2. Otherwise every degree is at least `m + 1`. Fix `v`. For distinct neighbours
   `u₁, u₂` of `v`, the sets `N(uᵢ) \ {v}` are disjoint, since a common vertex would
   close a `C₄`. So `deg v * m ≤ N - 1`, which forces `deg v ≤ m + 1`.
3. So the graph is `(m+1)`-regular on `m² + m + 3` vertices. Both numbers are odd,
   which contradicts the handshake lemma.
-/

namespace Erdos552

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a `C₄`-free graph with minimum degree at least `m + 1`,
`deg v * m ≤ |V| - 1` for every vertex `v`. -/
theorem degree_mul_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ¬ (cycleGraph 4).IsContained G) (m : ℕ) (hmin : ∀ v, m + 1 ≤ G.degree v) (v : V) :
    G.degree v * m ≤ Fintype.card V - 1 := by
  let T : V → Finset V := fun u => (G.neighborFinset u).erase v
  have hsub : (G.neighborFinset v).biUnion T ⊆ Finset.univ.erase v := by
    intro x hx
    simp only [Finset.mem_biUnion, T, Finset.mem_erase] at hx
    obtain ⟨u, -, hxv, -⟩ := hx
    exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
  have hdisj : ((G.neighborFinset v : Finset V) : Set V).PairwiseDisjoint T := by
    intro u₁ hu₁ u₂ hu₂ hne
    show Disjoint (T u₁) (T u₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [T, Finset.mem_erase, mem_neighborFinset] at hx₁ hx₂
    simp only [Finset.mem_coe, mem_neighborFinset] at hu₁ hu₂
    exact hG (cycle4_of_two_common (Ne.symm hx₁.1) hne hu₁ hx₁.2.symm hu₂ hx₂.2.symm)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ] at hcard
  have hterm : ∀ u ∈ G.neighborFinset v, m ≤ (T u).card := by
    intro u hu
    have hvu : v ∈ G.neighborFinset u := by
      rw [mem_neighborFinset] at hu ⊢
      exact hu.symm
    simp only [T]
    rw [Finset.card_erase_of_mem hvu, card_neighborFinset_eq_degree]
    have := hmin u
    omega
  have hsum := Finset.card_nsmul_le_sum (G.neighborFinset v) (fun u => (T u).card) m hterm
  rw [smul_eq_mul, card_neighborFinset_eq_degree] at hsum
  omega

/-- For even `m ≥ 4`, every graph on `m² + m + 3` vertices contains `C₄`, or its
complement contains `K_{1,m²+2}`. -/
theorem upper_of_even (m n N : ℕ) (hm : 4 ≤ m) (heven : Even m) (hn : n = m ^ 2 + 2)
    (hN : N = m ^ 2 + m + 3) (G : SimpleGraph (Fin N)) :
    (cycleGraph 4).IsContained G ∨ (completeBipartiteGraph Unit (Fin n)).IsContained Gᶜ := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hG, hS⟩ := hcon
  -- Step 1: minimum degree at least `m + 1`.
  have hmin : ∀ v, m + 1 ≤ G.degree v := by
    intro v
    by_contra hlt
    apply hS
    rw [star_contained_iff_degree]
    refine ⟨v, ?_⟩
    rw [degree_compl, Fintype.card_fin]
    have hle : G.degree v ≤ m := by omega
    subst hn hN
    obtain ⟨d, hd⟩ : ∃ d, G.degree v = d := ⟨_, rfl⟩
    rw [hd] at hle ⊢
    generalize m ^ 2 = M
    omega
  -- Step 2: maximum degree at most `m + 1`.
  have hreg : ∀ v, G.degree v = m + 1 := by
    intro v
    have h1 := degree_mul_le hG m hmin v
    rw [Fintype.card_fin] at h1
    have h2 := hmin v
    by_contra hne
    obtain ⟨d, hd⟩ : ∃ d, G.degree v = d := ⟨_, rfl⟩
    rw [hd] at h1 h2 hne
    have h3 : m + 2 ≤ d := by omega
    have h4 : (m + 2) * m ≤ d * m := Nat.mul_le_mul_right m h3
    subst hN
    have h6 : d * m ≤ m ^ 2 + m + 2 := by omega
    nlinarith
  -- Step 3: parity.
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  obtain ⟨k, rfl⟩ := heven
  subst hN
  have hodd : ((k + k) ^ 2 + (k + k) + 3) * (k + k + 1)
      = 2 * (4 * k ^ 3 + 4 * k ^ 2 + 4 * k + 1) + 1 := by ring
  rw [hodd] at hsum
  generalize 4 * k ^ 3 + 4 * k ^ 2 + 4 * k + 1 = X at hsum
  generalize #G.edgeFinset = E at hsum
  omega

end Erdos552
