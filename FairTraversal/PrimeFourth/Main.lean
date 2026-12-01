module

public import FairTraversal.PGroup.OrderP
public import FairTraversal.PrimeFourth.IndexSq
public import FairTraversal.PrimeFourth.Small

/-!
# Groups of order `p ^ 4`, `p` odd (paper, Theorem 4.5)

Class at most two is stage 1. In class three the deletion induction
(`hasFairMixture_of_deletion_induction`) is applied; for an essential deletion
`H = closure (S \ {c, c⁻¹}) ≠ ⊤`:

* `H` normal (this includes `|H| = 1` and `|H| = p ^ 3`): normal lift;
* `H` not normal of order `p`: sparse cycles (`hasFairMixture_of_card_deletion_eq_prime`);
* `H` not normal of order `p ^ 2`: sweep lifts (`liftsAlong_of_card_sq`).
-/

@[expose] public section

namespace FairTraversal

open SimpleGraph

variable {G : Type} [Group G]

/-- Every generating set of a group of order `p ^ 4` and class three has a fair mixture. -/
theorem hasFairMixture_of_card_prime_pow_four [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hcard : Nat.card G = p ^ 4) (hclass : ¬ commutator G ≤ Subgroup.center G) :
    ∀ S : Set G, Subgroup.closure S = ⊤ → HasFairMixture S := by
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hodd : Odd (Nat.card G) := odd_card_of_isPGroup hp2 hG
  refine hasFairMixture_of_deletion_induction fun S hS c hc hc1 hdel => ?_
  have hsup := closure_diff_sup_zpowers hc
  have hcH : c ∉ Subgroup.closure (S \ {c, c⁻¹}) := by
    intro hmem
    apply hdel
    rw [← hS, ← hsup]
    exact (sup_eq_left.mpr (Subgroup.zpowers_le.mpr hmem)).symm
  have hsmall : ∀ cs : List G, (∀ x ∈ cs, x ∈ S \ {c, c⁻¹}) →
      (∃ l, PrefixPath cs l) ∧ EndpointProperty p cs := by
    intro cs hcs
    refine prefix_of_span_ne_top hp2 hcard cs fun htop => hdel (top_le_iff.mp ?_)
    rw [← htop]
    exact Subgroup.closure_mono fun x hx => hcs x hx
  have hprefix : ∀ cs : List G, (∀ x ∈ cs, x ∈ S \ {c, c⁻¹} ∧ x ≠ 1) → ∃ l, PrefixPath cs l :=
    fun cs hcs => (hsmall cs fun x hx => (hcs x hx).1).1
  by_cases hN : (Subgroup.closure (S \ {c, c⁻¹})).Normal
  · right
    refine rowMixture_of_liftsAlong hodd S c hc hcH hprefix fun cs hcs _ hspan => ?_
    refine liftsAlong_of_normal (hsmall cs hcs).1 ?_
    rw [hspan]
    infer_instance
  · rcases card_eq_of_not_normal hcard hN with h1 | h2
    · left
      exact hasFairMixture_of_card_deletion_eq_prime hp2 hG
        (not_isCyclic_of_not_commutator_le_center hclass) S hS c hc h1
    · right
      refine rowMixture_of_liftsAlong hodd S c hc hcH hprefix fun cs hcs _ hspan => ?_
      refine liftsAlong_of_card_sq hp2 hcard hclass (hspan ▸ h2) ?_ (hspan ▸ hN)
        (hsmall cs hcs).2
      rw [hspan, hsup, hS]

/-- **Every generating Cayley graph of a group of order `p ^ 4`, `p` an odd prime, has a fair
traversal.** -/
theorem hasFairTraversal_card_prime_pow_four {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ 4)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S) := by
  have := Fact.mk hp
  by_cases hclass : commutator G ≤ Subgroup.center G
  · exact classTwo_hasFairTraversal hp2 (IsPGroup.of_card hcard) hclass
      (isCyclic_commutator_of_card_prime_pow_four hcard hclass) S hS
  · exact (hasFairMixture_of_card_prime_pow_four hp2 hcard hclass S hS).hasFairTraversal
      (odd_card_of_isPGroup hp2 (IsPGroup.of_card hcard)) hS

end FairTraversal
