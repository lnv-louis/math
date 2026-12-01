module

public import FairTraversal.BlockLift
public import FairTraversal.ClassTwo.Sweep
public import FairTraversal.ClassTwo.Transversal

/-!
# The cyclic-defect lift (paper, Lemma 3.3)
-/

@[expose] public section

namespace FairTraversal

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- **Cyclic defect lift** (paper, Lemma 3.3). Let `K = ⟨H, c⟩` with `c ∉ H` and `δ ∈ H` such that
`⁅c, δ⁆` generates `⁅K, K⁆` modulo `H`. There are signs `η₁, …, η_{N-1}`, `N = [K : H]`, such that
the starts of the lift with transitions `δ ^ η * c ^ η` lie in pairwise distinct left cosets of
`H`, and the sum of the signs (the `c`-exponent of the last start) is prime to `p`. The case
`⁅K, K⁆ ≤ H` (`W = 0`, any `δ ∈ H`) is included. -/
theorem cyclicDefect_signs [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hclass : commutator G ≤ Subgroup.center G) (H : Subgroup G) {c δ : G} (hδ : δ ∈ H)
    (hc : c ∉ H)
    (hgen : ⁅H ⊔ Subgroup.zpowers c, H ⊔ Subgroup.zpowers c⁆ ≤ H ⊔ Subgroup.zpowers ⁅c, δ⁆) :
    ∃ ηs : List ℤˣ, ηs.length + 1 = H.relIndex (H ⊔ Subgroup.zpowers c) ∧
      (liftStarts c (ηs.map fun η => δ ^ ((η : ℤˣ) : ℤ)) ηs).Pairwise (fun x y => x⁻¹ * y ∉ H) ∧
      ¬ (p : ℤ) ∣ (ηs.map fun η : ℤˣ => (η : ℤ)).sum := by
  obtain ⟨m, b, hm, hb, hmb, hpow, hpw⟩ :=
    exists_sweep H (commute_transitions hclass δ c)
  rw [relIndex_closure_transitions hclass H hδ hgen] at hmb
  refine ⟨sweepWord m b, by rw [length_sweepWord hm hb, hmb], ?_, ?_⟩
  · rw [liftStarts_signed]
    exact hpw
  · have hp : p.Prime := Fact.out
    have hpm : p ∣ m :=
      prime_dvd_of_transition_pow_mem hG hclass H hδ hc ((hpow m).2 dvd_rfl)
    obtain ⟨n, hn⟩ := exists_relIndex_eq_prime_pow hG H (H ⊔ Subgroup.zpowers c)
    have hbdvd : b ∣ p ^ n := hn ▸ hmb ▸ Dvd.intro_left m rfl
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hbdvd
    refine not_dvd_sum_sweepWord hp hm hb hpm ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Or.inl (pow_zero p)
    · exact Or.inr (dvd_pow_self p hj.ne')

end FairTraversal
