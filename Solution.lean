module

public import FairTraversal

/-!
# Solution

Proves the declarations stated in `Challenge.lean` from the development in `FairTraversal/`.
The definitions `IsFairFamily` and `HasFairTraversal` are those of `FairTraversal/Defs.lean`, a
verbatim copy of the ones in `Challenge.lean`.
-/

@[expose] public section

namespace FairTraversal

open SimpleGraph

/-- Every generating Cayley graph of a finite `p`-group (`p` an odd prime) of nilpotency class at
most two with cyclic commutator subgroup has a fair traversal. -/
theorem fair_traversal_classTwo_cyclicCommutator {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hG : IsPGroup p G)
    (hclass : commutator G ≤ Subgroup.center G) (hcyc : IsCyclic (commutator G))
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S) :=
  haveI := Fact.mk hp
  classTwo_hasFairTraversal hp2 hG hclass hcyc S hS

/-- Every generating Cayley graph of a group of order `p ^ 3`, `p` an odd prime, has a fair
traversal. -/
theorem fair_traversal_card_prime_cube {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ 3)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S) :=
  haveI := Fact.mk hp
  classTwo_hasFairTraversal hp2 (IsPGroup.of_card hcard)
    (commutator_le_center_of_card_prime_cube hcard) (isCyclic_commutator_of_card_prime_cube hcard)
    S hS

/-- Every generating Cayley graph of a group of order `p ^ 4` and nilpotency class at most two,
`p` an odd prime, has a fair traversal. -/
theorem fair_traversal_card_prime_pow_four_classTwo {G : Type} [Group G] [Fintype G]
    [DecidableEq G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ 4)
    (hclass : commutator G ≤ Subgroup.center G)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S) :=
  haveI := Fact.mk hp
  classTwo_hasFairTraversal hp2 (IsPGroup.of_card hcard) hclass
    (isCyclic_commutator_of_card_prime_pow_four hcard hclass) S hS

/-- Every generating Cayley graph of a group of order `p ^ 4`, `p` an odd prime, has a fair
traversal. -/
theorem fair_traversal_card_prime_pow_four {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ 4)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S) :=
  hasFairTraversal_card_prime_pow_four hp hp2 hcard S hS

end FairTraversal
