module

public import FairTraversal.Deletion
public import FairTraversal.ClassTwo.Functional
public import FairTraversal.PrimeFourth.SweepWord
public import FairTraversal.PrimeFourth.Structure

/-!
# Sweep lifts at index `p ^ 2` in class three (paper, Theorem 4.5, case `|H| = p ^ 2`)

Let `G` have order `p ^ 4` and class three, `H = span cs` of order `p ^ 2` not normal, and
`G = ⟨H, c⟩`. Property (E) gives a prefix path `Q` with endpoint `δ ∉ commutator G`. With
`M = H ⊔ commutator G` and `L : M → 𝔽_p` with kernel `H`, the function
`f j = L (c ^ j δ c ^ (-j))` is `quadFun p (L ⁅c, δ⁆) (L ⁅c, ⁅c, δ⁆⁆)` and is not zero, so a sweep
word exists; its prefixes give block starts in distinct cosets of `H`.
-/

@[expose] public section

namespace FairTraversal

open scoped commutatorElement

variable {G : Type} [Group G]

/-- (E) for the functional `H → H / (H ⊓ D)` gives a prefix path whose endpoint is not in the
commutator subgroup. -/
theorem exists_displacement_not_mem_commutator [Finite G] {p : ℕ} [Fact p.Prime]
    (hcard : Nat.card G = p ^ 4) (hclass : ¬ commutator G ≤ Subgroup.center G) {cs : List G}
    (hH : Nat.card (span cs) = p ^ 2) (hnn : ¬ (span cs).Normal) (hE : EndpointProperty p cs) :
    ∃ Q, PrefixPath cs Q ∧ Q.getLastD 1 ∉ commutator G := by
  have hp : p.Prime := Fact.out
  obtain ⟨hrel, hnorm⟩ := relIndex_inf_commutator hcard hclass hH hnn
  obtain ⟨f, hadd, hker⟩ := exists_functional_of_relIndex_dvd_prime (span cs)
    (span cs ⊓ commutator G) inf_le_left hnorm (by rw [hrel])
  have hex : ∃ x ∈ span cs, f x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hle : span cs ≤ span cs ⊓ commutator G := fun x hx => (hker x hx).mp (hcon x hx)
    rw [Subgroup.relIndex_eq_one.mpr hle] at hrel
    exact hp.one_lt.ne hrel
  obtain ⟨Q, hQ, hfQ⟩ := hE f hadd hex
  refine ⟨Q, hQ, fun hD => hfQ ?_⟩
  exact (hker _ hQ.getLastD_mem).mpr ⟨hQ.getLastD_mem, hD⟩

/-- The function `f` of the framework is `quadFun p (L ⁅c, δ⁆) (L ⁅c, ⁅c, δ⁆⁆)`. -/
theorem conj_functional_eq_quadFun {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (M : Subgroup G)
    [M.Normal] {c δ : G} (hδ : δ ∈ M) (L : G → ZMod p)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) (hLδ : L δ = 0)
    (h3 : ⁅c, ⁅c, ⁅c, δ⁆⁆⁆ = 1) (f : ZMod p → ZMod p)
    (hf : ∀ j : ℤ, f (j : ZMod p) = L (c ^ j * δ * c ^ (-j))) (x : ZMod p) :
    f x = quadFun p (L ⁅c, δ⁆) (L ⁅c, ⁅c, δ⁆⁆) x := by
  have hp : p.Prime := Fact.out
  have h2 : NeZero (2 : ZMod p) := by
    refine ⟨fun h => hp2 ?_⟩
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h')
  have hx : ((x.val : ℤ) : ZMod p) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h := hf (x.val : ℤ)
  rw [hx, functional_conj_pow M hδ L hadd h3, hLδ, zero_add] at h
  rw [h, quadFun, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_choose_two, ZMod.natCast_zmod_val]
  ring

/-- `[G : H] = p ^ 2`. -/
theorem relIndex_eq_sq [Finite G] {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 4)
    {H : Subgroup G} (hH : Nat.card H = p ^ 2) {c : G} (hgen : H ⊔ Subgroup.zpowers c = ⊤) :
    H.relIndex (H ⊔ Subgroup.zpowers c) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  rw [hgen, Subgroup.relIndex_top_right]
  have hmul := H.card_mul_index
  rw [hH, hcard] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hmul]; ring)

/-- **Sweep lifts** (paper, Theorem 4.5, case `|H| = p ^ 2`). -/
theorem liftsAlong_of_card_sq [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hcard : Nat.card G = p ^ 4) (hclass : ¬ commutator G ≤ Subgroup.center G) {cs : List G}
    {c : G} (hH : Nat.card (span cs) = p ^ 2) (hgen : span cs ⊔ Subgroup.zpowers c = ⊤)
    (hnn : ¬ (span cs).Normal) (hE : EndpointProperty p cs) : LiftsAlong cs c := by
  obtain ⟨Q, hQ, hδD⟩ := exists_displacement_not_mem_commutator hcard hclass hH hnn hE
  have hδH : Q.getLastD 1 ∈ span cs := hQ.getLastD_mem
  have hMn : (span cs ⊔ commutator G).Normal := normal_of_commutator_le le_sup_right
  have hidx : (span cs ⊔ commutator G).index = p := index_sup_commutator hcard hclass hH hnn
  have hHM : span cs ≤ span cs ⊔ commutator G := le_sup_left
  have hcM : c ∉ span cs ⊔ commutator G := by
    intro hc
    have htop : span cs ⊔ commutator G = ⊤ :=
      top_le_iff.mp (hgen ▸ sup_le hHM (Subgroup.zpowers_le.mpr hc))
    rw [htop, Subgroup.index_top] at hidx
    exact (Fact.out : p.Prime).one_lt.ne hidx
  have hcp : c ^ p ∈ span cs ⊔ commutator G := by
    have := Subgroup.pow_index_mem (span cs ⊔ commutator G) c
    rwa [hidx] at this
  obtain ⟨hrel, hnormHM⟩ := relIndex_sup_commutator hcard hclass hH hnn
  obtain ⟨L, hadd, hker⟩ := exists_functional_of_relIndex_dvd_prime
    (span cs ⊔ commutator G) (span cs) hHM hnormHM (by rw [hrel])
  obtain ⟨f, hf⟩ := exists_conj_functional (span cs ⊔ commutator G) hcp (hHM hδH) L hadd
  have hmemD : ∀ x y : G, ⁅x, y⁆ ∈ span cs ⊔ commutator G := fun x y =>
    (le_sup_right : commutator G ≤ _)
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  have hLδ : L (Q.getLastD 1) = 0 := (hker _ (hHM hδH)).2 hδH
  have hfun : f = quadFun p (L ⁅c, Q.getLastD 1⁆) (L ⁅c, ⁅c, Q.getLastD 1⁆⁆) :=
    funext fun x => conj_functional_eq_quadFun hp2 _ (hHM hδH) L hadd hLδ
      (commutatorElement_triple_eq_one hcard c c c _) f hf x
  have hne : L ⁅c, Q.getLastD 1⁆ ≠ 0 ∨ L ⁅c, ⁅c, Q.getLastD 1⁆⁆ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact not_both_mem hcard hclass hH hnn hgen hδH hδD
      ⟨(hker _ (hmemD _ _)).1 hcon.1, (hker _ (hmemD _ _)).1 hcon.2⟩
  obtain ⟨ws, hlen, hnodup⟩ := exists_sweep_word p hp2 _ _ (L (c ^ p)) hne
  rw [← hfun] at hnodup
  refine ⟨(ws.map fun w => signedBlock Q w.1) ++ [Q], ws.map fun w => w.2, ?_, by simp, ?_, ?_⟩
  · intro Q' hQ'
    rcases List.mem_append.mp hQ' with h | h
    · obtain ⟨w, -, rfl⟩ := List.mem_map.mp h
      exact hQ.signedBlock w.1
    · rw [List.mem_singleton.mp h]
      exact hQ
  · rw [relIndex_eq_sq hcard hH hgen, List.length_append, List.length_map, List.length_singleton]
    exact hlen
  · have hdisp : (((ws.map fun w => signedBlock Q w.1) ++ [Q]).map fun Q => Q.getLastD 1) =
        (ws.map fun w => Q.getLastD 1 ^ ((w.1 : ℤˣ) : ℤ)) ++ [Q.getLastD 1] := by
      rw [List.map_append, List.map_map]
      congr 1
      exact List.map_congr_left fun w _ => getLastD_signedBlock hQ.1.1 w.1
    rw [hdisp, liftStarts_append_singleton _ _ _ _ (by simp), liftStarts_eq_map_inits,
      List.pairwise_map]
    have hpw : ws.inits.Pairwise fun a b =>
        sweepLabel p f (L (c ^ p)) a ≠ sweepLabel p f (L (c ^ p)) b :=
      List.pairwise_map.mp hnodup
    exact hpw.imp fun {a b} hab hmem => hab
      ((signedProd_mem_iff (span cs ⊔ commutator G) (span cs) hidx hHM hcM (hHM hδH) L hadd hker
        f hf a b).mp hmem)

end FairTraversal
