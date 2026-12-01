module

public import FairTraversal.ClassTwo.CyclicDefect
public import FairTraversal.ClassTwo.Functional

/-!
# One enlargement of the prefix recursion (paper, Section 3 and Lemma 3.5)

`classTwo_enlarge` passes from an ordering `cs` to `cs ++ [c]`: existence of a prefix-saturating
path and the endpoint property (E) are both preserved.
-/

@[expose] public section

namespace FairTraversal

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- (E) supplies a prefix path whose endpoint `δ` has `⁅c, δ⁆` generating the relative defect. -/
theorem exists_generating_displacement [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hclass : commutator G ≤ Subgroup.center G) (hcyc : IsCyclic (commutator G))
    {cs : List G} (c : G) (hex : ∃ l, PrefixPath cs l) (hE : EndpointProperty p cs) :
    ∃ l, PrefixPath cs l ∧
      ⁅span cs ⊔ Subgroup.zpowers c, span cs ⊔ Subgroup.zpowers c⁆ ≤
        span cs ⊔ Subgroup.zpowers ⁅c, l.getLastD 1⁆ := by
  obtain ⟨f, hadd, hdet, hne⟩ := exists_detecting_functional hG hclass hcyc (span cs) c
  by_cases hD : ⁅span cs ⊔ Subgroup.zpowers c, span cs ⊔ Subgroup.zpowers c⁆ ≤ span cs
  · obtain ⟨l, hl⟩ := hex
    exact ⟨l, hl, hD.trans le_sup_left⟩
  · obtain ⟨l, hl, hfl⟩ := hE f hadd (hne hD)
    exact ⟨l, hl, hdet _ hl.getLastD_mem hfl⟩

/-- **The lifted family with a free last block.** There are a prefix path `Q` of `cs` and signs
`ηs` with sum prime to `p` such that, for every prefix path `Q'` of `cs`, running `Q` or its
translated reverse (according to the sign of the following join) in all blocks but the last and
`Q'` in the last block gives a prefix path of `cs ++ [c]`. -/
theorem classTwo_lift_family [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hclass : commutator G ≤ Subgroup.center G) (hcyc : IsCyclic (commutator G))
    {cs : List G} {c : G} (hc : c ∉ span cs) (hex : ∃ l, PrefixPath cs l)
    (hE : EndpointProperty p cs) :
    ∃ (Q : List G) (ηs : List ℤˣ), PrefixPath cs Q ∧
      ¬ (p : ℤ) ∣ (ηs.map fun η : ℤˣ => (η : ℤ)).sum ∧
      ∀ Q', PrefixPath cs Q' →
        PrefixPath (cs ++ [c]) (liftPath c (ηs.map (signedBlock Q) ++ [Q']) ηs) ∧
        (liftPath c (ηs.map (signedBlock Q) ++ [Q']) ηs).getLastD 1 =
          (liftStarts c (ηs.map fun η => Q.getLastD 1 ^ ((η : ℤˣ) : ℤ)) ηs).getLastD 1 *
            Q'.getLastD 1 := by
  obtain ⟨Q, hQ, hgen⟩ := exists_generating_displacement hG hclass hcyc c hex hE
  obtain ⟨ηs, hlen, hdist, hsum⟩ := cyclicDefect_signs hG hclass (span cs) hQ.getLastD_mem hc hgen
  refine ⟨Q, ηs, hQ, hsum, fun Q' hQ' => ?_⟩
  have hdisp : ((ηs.map (signedBlock Q) ++ [Q']).map fun Q => Q.getLastD 1) =
      (ηs.map fun η => Q.getLastD 1 ^ ((η : ℤˣ) : ℤ)) ++ [Q'.getLastD 1] := by
    rw [List.map_append, List.map_map]
    congr 1
    exact List.map_congr_left fun η _ => getLastD_signedBlock hQ.1.1 η
  have hstarts : liftStarts c ((ηs.map (signedBlock Q) ++ [Q']).map fun Q => Q.getLastD 1) ηs =
      liftStarts c (ηs.map fun η => Q.getLastD 1 ^ ((η : ℤˣ) : ℤ)) ηs := by
    rw [hdisp, liftStarts_append_singleton _ _ _ _ (by simp)]
  have hall : ∀ Q'' ∈ ηs.map (signedBlock Q) ++ [Q'], PrefixPath cs Q'' := by
    intro Q'' hQ''
    rcases List.mem_append.mp hQ'' with h | h
    · obtain ⟨η, -, rfl⟩ := List.mem_map.mp h
      exact hQ.signedBlock η
    · rw [List.mem_singleton.mp h]
      exact hQ'
  have hlen' : ηs.length + 1 = (ηs.map (signedBlock Q) ++ [Q']).length := by simp
  constructor
  · refine PrefixPath.liftPath hc hall hlen' (by rw [← hlen', hlen]) ?_
    rw [hstarts]
    exact hdist
  · rw [getLastD_liftPath c _ ηs (fun Q'' h => (hall Q'' h).1.ne_nil) hlen', hstarts]
    simp

/-- An additive functional on `H ⊔ ⟨c⟩` that vanishes on `H` and at `c` vanishes identically. -/
theorem additive_eq_zero_of_sup {A : Type*} [AddCommGroup A] (H : Subgroup G) (c : G) (f : G → A)
    (hadd : ∀ x ∈ H ⊔ Subgroup.zpowers c, ∀ y ∈ H ⊔ Subgroup.zpowers c, f (x * y) = f x + f y)
    (hH : ∀ x ∈ H, f x = 0) (hc : f c = 0) : ∀ x ∈ H ⊔ Subgroup.zpowers c, f x = 0 := by
  have hK : H ⊔ Subgroup.zpowers c = Subgroup.closure ((H : Set G) ∪ {c}) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.zpowers_eq_closure]
  have h1 : f 1 = 0 := by simpa using hadd 1 (one_mem _) 1 (one_mem _)
  intro x hx
  have hx' := hx
  rw [hK] at hx'
  induction hx' using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact hH y hy
    · rw [Set.mem_singleton_iff.mp hy]
      exact hc
  | one => exact h1
  | mul y z hy hz ihy ihz =>
    rw [hadd y (hK ▸ hy) z (hK ▸ hz), ihy (hK ▸ hy), ihz (hK ▸ hz), add_zero]
  | inv y hy ihy =>
    have h2 := hadd y (hK ▸ hy) y⁻¹ (inv_mem (hK ▸ hy))
    rw [mul_inv_cancel, h1, ihy (hK ▸ hy), zero_add] at h2
    exact h2.symm

/-- An additive functional sends inverses to negatives. -/
theorem additive_inv {A : Type*} [AddCommGroup A] (K : Subgroup G) (f : G → A)
    (hadd : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x + f y) {x : G} (hx : x ∈ K) : f x⁻¹ = -f x := by
  have h1 : f 1 = 0 := by simpa using hadd 1 (one_mem _) 1 (one_mem _)
  have h2 := hadd x hx x⁻¹ (inv_mem hx)
  rw [mul_inv_cancel, h1] at h2
  exact eq_neg_of_add_eq_zero_right h2.symm

/-- The value of an additive functional vanishing on `H` at the last start of a signed lift:
`f g_N = (∑ η) • f c`. -/
theorem map_getLastD_liftStarts_signed {A : Type*} [AddCommGroup A] (H : Subgroup G) (c δ : G)
    (hδ : δ ∈ H) (f : G → A)
    (hadd : ∀ x ∈ H ⊔ Subgroup.zpowers c, ∀ y ∈ H ⊔ Subgroup.zpowers c, f (x * y) = f x + f y)
    (hH : ∀ x ∈ H, f x = 0) (ηs : List ℤˣ) :
    f ((liftStarts c (ηs.map fun η => δ ^ ((η : ℤˣ) : ℤ)) ηs).getLastD 1) =
      (ηs.map fun η : ℤˣ => (η : ℤ)).sum • f c := by
  have hcK : c ∈ H ⊔ Subgroup.zpowers c :=
    (le_sup_right : Subgroup.zpowers c ≤ _) (Subgroup.mem_zpowers c)
  rw [map_getLastD_liftStarts _ f hadd hcK (fun d hd => by
    obtain ⟨η, -, rfl⟩ := List.mem_map.mp hd
    exact (le_sup_left : H ≤ _) (Subgroup.zpow_mem _ hδ _)) ηs]
  induction ηs with
  | nil => simp
  | cons η ηs ih =>
    rw [List.map_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, ih, List.map_cons,
      List.sum_cons, add_smul, hH _ (Subgroup.zpow_mem _ hδ _), zero_add]

/-- **One enlargement** (paper, Lemmas 3.3 and 3.5). -/
theorem classTwo_enlarge [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hG : IsPGroup p G)
    (hclass : commutator G ≤ Subgroup.center G) (hcyc : IsCyclic (commutator G))
    (cs : List G) (c : G) (hex : ∃ l, PrefixPath cs l) (hE : EndpointProperty p cs) :
    (∃ l, PrefixPath (cs ++ [c]) l) ∧ EndpointProperty p (cs ++ [c]) := by
  by_cases hc : c ∈ span cs
  · obtain ⟨l, hl⟩ := hex
    exact ⟨⟨l, hl.append_of_mem hc⟩, hE.append_of_mem hc⟩
  obtain ⟨Q, ηs, hQ, hsum, hfam⟩ := classTwo_lift_family hG hclass hcyc hc hex hE
  refine ⟨⟨_, (hfam Q hQ).1⟩, ?_⟩
  intro f hadd hne
  rw [span_append_singleton] at hadd hne
  have hHK : span cs ≤ span cs ⊔ Subgroup.zpowers c := le_sup_left
  have hcK : c ∈ span cs ⊔ Subgroup.zpowers c :=
    (le_sup_right : Subgroup.zpowers c ≤ _) (Subgroup.mem_zpowers c)
  set g := (liftStarts c (ηs.map fun η => Q.getLastD 1 ^ ((η : ℤˣ) : ℤ)) ηs).getLastD 1 with hg
  have hgK : g ∈ span cs ⊔ Subgroup.zpowers c := by
    refine getLastD_liftStarts_mem _ hcK (fun d hd => ?_) ηs
    obtain ⟨η, -, rfl⟩ := List.mem_map.mp hd
    exact Subgroup.zpow_mem _ (hHK hQ.getLastD_mem) _
  by_cases hH : ∃ x ∈ span cs, f x ≠ 0
  · -- the last block is free: one of a detecting path and its reverse works
    obtain ⟨Q₁, hQ₁, hf₁⟩ := hE f (fun x hx y hy => hadd x (hHK hx) y (hHK hy)) hH
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
    by_cases h0 : f g + f (Q₁.getLastD 1) = 0
    · refine ⟨_, (hfam _ hQ₁.revPath).1, ?_⟩
      rw [(hfam _ hQ₁.revPath).2, hadd _ hgK _ (hHK hQ₁.revPath.getLastD_mem),
        getLastD_revPath hQ₁.1.1, additive_inv _ f hadd (hHK hQ₁.getLastD_mem)]
      intro h
      apply hf₁
      have : (2 : ZMod p) * f (Q₁.getLastD 1) = 0 := by linear_combination h0 - h
      exact (mul_eq_zero.mp this).resolve_left h2
    · refine ⟨_, (hfam _ hQ₁).1, ?_⟩
      rw [(hfam _ hQ₁).2, hadd _ hgK _ (hHK hQ₁.getLastD_mem)]
      exact h0
  · -- `f` vanishes on `span cs`: it detects the `c`-exponent of the last start
    push Not at hH
    refine ⟨_, (hfam Q hQ).1, ?_⟩
    rw [(hfam Q hQ).2, hadd _ hgK _ (hHK hQ.getLastD_mem), hH _ hQ.getLastD_mem, add_zero, hg,
      map_getLastD_liftStarts_signed (span cs) c _ hQ.getLastD_mem f hadd hH]
    have hfc : f c ≠ 0 := by
      intro h
      obtain ⟨x, hx, hfx⟩ := hne
      exact hfx (additive_eq_zero_of_sup (span cs) c f hadd hH h x hx)
    rw [zsmul_eq_mul]
    exact mul_ne_zero (fun h => hsum ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)) hfc

end FairTraversal
