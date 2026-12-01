module

public import Mathlib

/-
The definitions `IsFairFamily` and `HasFairTraversal` are copied verbatim, docstrings included,
from `Challenge.lean` of the entry `palomar/gillibert-fair-traversal` in
koolkao/left-to-solve-palomar, commit 1f63617cfa38f5b7188862cfabc0f6f6118f9733
(Copyright 2026 Ming-Chih Kao, Apache License 2.0; Palomar entry PALOMAR-2026-11-28-000040).
The three theorem statements and the rest of this file are new. See `NOTICE`.
-/

/-!
# Fair traversals of Cayley graphs of odd `p`-groups of class at most two and of order `p ^ 4`

**Fair Traversal Conjecture** (Luc Gillibert and GPT 6 Astra, note dated 17 November 2026,
<https://github.com/Gillibert/ConjecturesGillibert/blob/main/fair_traversal_conjecture.tex>).
Every connected vertex-transitive graph has a nonempty finite multiset of Hamiltonian paths in
which every edge occurs equally often. The conjecture is open and is **not** claimed here.

The theorems below prove the conclusion for Cayley graphs of some `p`-groups, `p` an odd prime.
`SimpleGraph.mulCayley S` is Mathlib's undirected Cayley graph on generators `S`: `u ~ v` iff
`u ≠ v` and `u * g = v` or `v * g = u` for some `g ∈ S`. The set `S` is arbitrary (it need not be
inverse-closed and may contain `1`); `Subgroup.closure S = ⊤` says that it generates, which for a
Cayley graph is connectedness. Nilpotency class at most two is written `commutator G ≤ center G`.

* `fair_traversal_classTwo_cyclicCommutator`: `G` a finite `p`-group of class at most two with
  cyclic commutator subgroup.
* `fair_traversal_card_prime_cube`: every group of order `p ^ 3`.
* `fair_traversal_card_prime_pow_four_classTwo`: every group of order `p ^ 4` and class at most two.
* `fair_traversal_card_prime_pow_four`: every group of order `p ^ 4`.

The second and third statements are special cases of the first (such groups have class at most two
and a commutator subgroup of order at most `p`). The hypotheses do not exclude abelian or trivial
`G`; fair traversals of connected Cayley graphs of finite abelian groups were proved earlier in
the Palomar entry PALOMAR-2026-11-28-000040 of M.-C. Kao, whose definitions `IsFairFamily` and
`HasFairTraversal` are reused below. The fourth statement contains the third.

Not covered: `p = 2`; class-two groups with non-cyclic commutator subgroup; groups of class three
or more whose order is not `p ^ 4`; vertex-transitive graphs that are not Cayley graphs.
-/

@[expose] public section

namespace FairTraversal

open SimpleGraph

/-- A fair family of walks: `r` walks `P i`, the `i`-th from `(ends i).1` to `(ends i).2`, each of them
Hamiltonian, such that each edge of `G` is an edge of exactly `k` of them. -/
def IsFairFamily {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {r : ℕ}
    (ends : Fin r → V × V) (P : ∀ i, G.Walk (ends i).1 (ends i).2) (k : ℕ) : Prop :=
  (∀ i, (P i).IsHamiltonian) ∧
    ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

/-- Fair Traversal holds for `G`: some nonempty finite family of Hamiltonian paths (repetitions allowed)
covers every edge the same positive number of times. -/
def HasFairTraversal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (r : ℕ) (ends : Fin r → V × V) (P : ∀ i, G.Walk (ends i).1 (ends i).2) (k : ℕ),
    0 < r ∧ 0 < k ∧ IsFairFamily G ends P k

/-- Every generating Cayley graph of a finite `p`-group (`p` an odd prime) of nilpotency class at
most two with cyclic commutator subgroup has a fair traversal. -/
theorem fair_traversal_classTwo_cyclicCommutator {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hG : IsPGroup p G)
    (hclass : commutator G ≤ Subgroup.center G) (hcyc : IsCyclic (commutator G))
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S) := by
  sorry

/-- Every generating Cayley graph of a group of order `p ^ 3`, `p` an odd prime, has a fair
traversal. -/
theorem fair_traversal_card_prime_cube {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ 3)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S) := by
  sorry

/-- Every generating Cayley graph of a group of order `p ^ 4` and nilpotency class at most two,
`p` an odd prime, has a fair traversal. -/
theorem fair_traversal_card_prime_pow_four_classTwo {G : Type} [Group G] [Fintype G]
    [DecidableEq G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ 4)
    (hclass : commutator G ≤ Subgroup.center G)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S) := by
  sorry

/-- Every generating Cayley graph of a group of order `p ^ 4`, `p` an odd prime, has a fair
traversal. -/
theorem fair_traversal_card_prime_pow_four {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ 4)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S) := by
  sorry

end FairTraversal
