module

public import FairTraversal.ClassTwo.Main
public import FairTraversal.SmallOrder
public import FairTraversal.Transport

/-!
# Proper subgroups of a group of order `p ^ 4`

Every proper subgroup has order dividing `p ^ 3`, hence class at most two and cyclic commutator
subgroup, so the class-two theorem (`classTwo_prefix`) applies to it; the result is transported
to the ambient group along the inclusion (paper, Corollary 3.2, last sentence).
-/

@[expose] public section

namespace FairTraversal

variable {G : Type*} [Group G]

/-- A proper subgroup of a group of order `p ^ 4` has order dividing `p ^ 3`. -/
theorem card_dvd_cube_of_ne_top [Finite G] {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 4)
    {K : Subgroup G} (hK : K ≠ ⊤) : Nat.card K ∣ p ^ 3 := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, hj, hKc⟩ := (Nat.dvd_prime_pow hp).1 (hcard ▸ K.card_subgroup_dvd_card)
  have hj4 : j ≠ 4 := by
    rintro rfl
    exact hK (Subgroup.eq_top_of_card_eq K (by rw [hKc, hcard]))
  rw [hKc]
  exact pow_dvd_pow p (by omega)

/-- A group of order dividing `p ^ 3` has class at most two and cyclic commutator subgroup. -/
theorem classTwo_of_card_dvd_cube {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]
    (h : Nat.card K ∣ p ^ 3) :
    commutator K ≤ Subgroup.center K ∧ IsCyclic (commutator K) := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, hj, hKc⟩ := (Nat.dvd_prime_pow hp).1 h
  have hidx : (Subgroup.center K).index ∣ p ^ 2 := by
    by_cases hj3 : j = 3
    · obtain ⟨k, hk, -, hi⟩ := exists_card_center_eq (n := 2) (hj3 ▸ hKc)
      exact hi ▸ pow_dvd_pow p (by omega)
    · exact ((Subgroup.center K).index_dvd_card.trans hKc.dvd).trans (pow_dvd_pow p (by omega))
  exact ⟨commutator_le_center_of_index_center_dvd (p := p) hidx,
    isCyclic_commutator_of_index_center_dvd (p := p) hidx⟩

/-- **Transport of the class-two theorem to a subgroup**: if the group `↥(span cs)` has class at
most two and cyclic commutator subgroup, `cs` has a prefix path and property (E) in `G`. -/
theorem prefix_of_span_classTwo [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hG : IsPGroup p G) (cs : List G)
    (h1 : commutator (span cs) ≤ Subgroup.center (span cs))
    (h2 : IsCyclic (commutator (span cs))) :
    (∃ l, PrefixPath cs l) ∧ EndpointProperty p cs := by
  let cs' : List (span cs) := cs.attach.map fun c => ⟨c.1, Subgroup.subset_closure c.2⟩
  have hmap : cs'.map (span cs).subtype = cs := by
    simp only [cs', List.map_map]
    exact List.attach_map_subtype_val cs
  have hinj : Function.Injective (span cs).subtype := Subgroup.subtype_injective _
  obtain ⟨⟨l, hl⟩, hE⟩ := classTwo_prefix hp2 (hG.to_subgroup (span cs)) h1 h2 cs'
  have h3 := hl.map (span cs).subtype hinj
  have h4 := hE.map (span cs).subtype hinj
  rw [hmap] at h3 h4
  exact ⟨⟨_, h3⟩, h4⟩

/-- Prefix paths and property (E) for every ordering that does not generate a group of order
`p ^ 4`. -/
theorem prefix_of_span_ne_top [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hcard : Nat.card G = p ^ 4) (cs : List G) (hne : span cs ≠ ⊤) :
    (∃ l, PrefixPath cs l) ∧ EndpointProperty p cs := by
  obtain ⟨h1, h2⟩ := classTwo_of_card_dvd_cube (K := span cs) (card_dvd_cube_of_ne_top hcard hne)
  exact prefix_of_span_classTwo hp2 (IsPGroup.of_card hcard) cs h1 h2

/-- A subgroup of a group of order `p ^ 4` that is not normal has order `p` or `p ^ 2`. -/
theorem card_eq_of_not_normal [Finite G] {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 4)
    {H : Subgroup G} (hnn : ¬ H.Normal) : Nat.card H = p ∨ Nat.card H = p ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, hj, hHc⟩ := (Nat.dvd_prime_pow hp).1 (hcard ▸ H.card_subgroup_dvd_card)
  have hj0 : j ≠ 0 := by
    rintro rfl
    have hbot : H = ⊥ := Subgroup.card_eq_one.mp (by simpa using hHc)
    exact hnn (by rw [hbot]; infer_instance)
  have hj4 : j ≠ 4 := by
    rintro rfl
    have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by rw [hHc, hcard])
    exact hnn (by rw [htop]; infer_instance)
  have hj3 : j ≠ 3 := by
    rintro rfl
    have hidx : H.index = p := by
      have hmul := H.card_mul_index
      rw [hHc, hcard] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) (by rw [hmul]; ring)
    have := (IsPGroup.of_card hcard).isNilpotent
    exact hnn (Subgroup.NormalizerCondition.normal_of_coatom H
      Group.normalizerCondition_of_isNilpotent (Subgroup.isCoatom_of_index_prime (hidx ▸ hp)))
  have hj12 : j = 1 ∨ j = 2 := by omega
  rcases hj12 with rfl | rfl
  · exact Or.inl (by rw [hHc, pow_one])
  · exact Or.inr hHc

end FairTraversal
