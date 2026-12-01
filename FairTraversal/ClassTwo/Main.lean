module

public import FairTraversal.Prefix
public import FairTraversal.ClassTwo.Enlarge

/-!
# Class at most two with cyclic commutator subgroup (paper, Theorem 3.1, cyclic case)

`classTwo_prefix` is the general statement: for **every** list `cs` of group elements
there is a prefix-saturating Hamiltonian list of `span cs`, and the prefix-saturating lists of
`cs` have the endpoint property (E).
-/

@[expose] public section

namespace FairTraversal

open SimpleGraph

/-- **Theorem 3.1 of the paper, cyclic case, with property (E)** (Lemmas 3.3 and 3.5). -/
theorem classTwo_prefix {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hG : IsPGroup p G) (hclass : commutator G ≤ Subgroup.center G)
    (hcyc : IsCyclic (commutator G)) (cs : List G) :
    (∃ l, PrefixPath cs l) ∧ EndpointProperty p cs := by
  induction cs using List.reverseRecOn with
  | nil => exact ⟨⟨[1], prefixPath_nil⟩, endpointProperty_nil p⟩
  | append_singleton cs c ih => exact classTwo_enlarge hp2 hG hclass hcyc cs c ih.1 ih.2

/-- A finite `p`-group with `p` odd has odd order. -/
theorem odd_card_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hG : IsPGroup p G) : Odd (Nat.card G) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  rw [hn]
  exact ((Fact.out : p.Prime).odd_of_ne_two hp2).pow

/-- Every generating Cayley graph of a finite `p`-group (`p` odd) of class at most two with cyclic
commutator subgroup has a fair traversal. -/
theorem classTwo_hasFairTraversal {G : Type} [Group G] [Fintype G] [DecidableEq G] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hG : IsPGroup p G) (hclass : commutator G ≤ Subgroup.center G)
    (hcyc : IsCyclic (commutator G)) (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S) :=
  hasFairTraversal_of_prefixPaths (odd_card_of_isPGroup hp2 hG) S hS
    fun cs _ => (classTwo_prefix hp2 hG hclass hcyc cs).1

end FairTraversal
