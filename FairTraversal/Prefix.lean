module

public import FairTraversal.Averaging
public import FairTraversal.RatWeights
public import FairTraversal.ProfileConvexHull

/-!
# The prefix criterion (paper, Proposition 2.3)

If every ordering of generators has a prefix-saturating Hamiltonian list, the Cayley graph of a
group of odd order has a fair traversal.

`exists_fair_prefix_mixture` is assembled from the leaves of this file,
`convexHull_eq_prefixPolytope` and `exists_rat_weights_of_mem_convexHull`;
`hasFairTraversal_of_prefixPaths` follows by `hasFairTraversal_of_rat_weighted_paths`.
-/

@[expose] public section

namespace FairTraversal

open SimpleGraph

/-- In a group of odd order no non-identity element is its own inverse. -/
private theorem ne_inv_self_of_odd {G : Type*} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    {s : G} (hs : s ≠ 1) : s ≠ s⁻¹ := by
  intro h
  have h2 : s ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [h]
    exact mul_inv_cancel s
  have hd2 : orderOf s ∣ 2 := orderOf_dvd_of_pow_eq_one h2
  have hdn : orderOf s ∣ Nat.card G := orderOf_dvd_natCard s
  have hc : Nat.Coprime 2 (Nat.card G) := Nat.coprime_two_left.mpr hodd
  exact hs (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc hd2 hdn))

/-- Colour representatives: one element of `S \ {1}` from each inverse pair `{s, s⁻¹}` that meets
`S \ {1}`. In odd order no representative is its own inverse. -/
theorem exists_colourReps {G : Type*} [Group G] [Finite G] [DecidableEq G]
    (hodd : Odd (Nat.card G)) (S : Set G) :
    ∃ R : Finset G, (∀ c ∈ R, c ∈ S ∧ c ≠ 1) ∧ (∀ s ∈ S, s ≠ 1 → s ∈ R ∨ s⁻¹ ∈ R) ∧
      ∀ a ∈ R, ∀ b ∈ R, a ≠ b⁻¹ := by
  have key : ∀ F : Finset G, (∀ s ∈ F, s ≠ 1) → ∃ R : Finset G, R ⊆ F ∧
      (∀ s ∈ F, s ∈ R ∨ s⁻¹ ∈ R) ∧ ∀ a ∈ R, ∀ b ∈ R, a ≠ b⁻¹ := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, by simp⟩
    | insert s F hs ih =>
      intro h1
      obtain ⟨R, hRF, hcov, hni⟩ := ih fun x hx => h1 x (Finset.mem_insert_of_mem hx)
      by_cases hsR : s ∈ R ∨ s⁻¹ ∈ R
      · refine ⟨R, hRF.trans (Finset.subset_insert _ _), fun x hx => ?_, hni⟩
        rcases Finset.mem_insert.mp hx with hxs | hx
        · rw [hxs]
          exact hsR
        · exact hcov x hx
      · rw [not_or] at hsR
        refine ⟨insert s R, Finset.insert_subset_insert _ hRF, fun x hx => ?_, fun a ha b hb => ?_⟩
        · rcases Finset.mem_insert.mp hx with hxs | hx
          · rw [hxs]
            exact Or.inl (Finset.mem_insert_self _ _)
          · exact (hcov x hx).imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)
        · rcases Finset.mem_insert.mp ha with has | ha <;>
            rcases Finset.mem_insert.mp hb with hbs | hb
          · rw [has, hbs]
            exact ne_inv_self_of_odd hodd (h1 _ (Finset.mem_insert_self _ _))
          · intro h
            refine hsR.2 ?_
            rw [← has, h, inv_inv]
            exact hb
          · intro h
            refine hsR.2 ?_
            rw [← hbs, ← h]
            exact ha
          · exact hni a ha b hb
  obtain ⟨R, hRF, hcov, hni⟩ := key (S.toFinite.toFinset.erase 1)
    (fun s hs => (Finset.mem_erase.mp hs).1)
  refine ⟨R, fun c hc => ?_, fun s hs hs1 => hcov s ?_, hni⟩
  · have h := Finset.mem_erase.mp (hRF hc)
    exact ⟨(Set.Finite.mem_toFinset _).mp h.2, h.1⟩
  · exact Finset.mem_erase.mpr ⟨hs1, (Set.Finite.mem_toFinset _).mpr hs⟩

/-- The representatives generate the same subgroup as `S`. -/
theorem closure_colourReps {G : Type*} [Group G] {S : Set G} {R : Finset G}
    (h1 : ∀ c ∈ R, c ∈ S ∧ c ≠ 1) (h2 : ∀ s ∈ S, s ≠ 1 → s ∈ R ∨ s⁻¹ ∈ R) :
    Subgroup.closure (R : Set G) = Subgroup.closure S := by
  refine le_antisymm (Subgroup.closure_mono fun c hc => (h1 c hc).1)
    ((Subgroup.closure_le _).mpr fun s hs => ?_)
  by_cases hs1 : s = 1
  · rw [hs1]
    exact Subgroup.one_mem _
  · rcases h2 s hs hs1 with h | h
    · exact Subgroup.subset_closure h
    · have h' := Subgroup.inv_mem _ (Subgroup.subset_closure (k := (R : Set G)) h)
      rw [inv_inv] at h'
      exact h'

/-- `t` pairwise non-inverse non-identity elements generate a subgroup with at least `2 t + 1`
elements. -/
theorem two_mul_card_add_one_le_card_closure {G : Type*} [Group G] [Finite G] [DecidableEq G]
    (T : Finset G) (h1 : ∀ c ∈ T, c ≠ 1) (hT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b⁻¹) :
    2 * T.card + 1 ≤ Nat.card (Subgroup.closure (T : Set G)) := by
  have hdisj : Disjoint T (T.image (·⁻¹)) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha'
    exact hT a ha b hb hba.symm
  have h1T : (1 : G) ∉ T ∪ T.image (·⁻¹) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact h1 1 h rfl
    · obtain ⟨b, hb, hb1⟩ := Finset.mem_image.mp h
      exact h1 b hb (inv_eq_one.mp hb1)
  have hcard : (insert 1 (T ∪ T.image (·⁻¹))).card = 2 * T.card + 1 := by
    rw [Finset.card_insert_of_notMem h1T, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ inv_injective]
    ring
  have hsub : ((insert 1 (T ∪ T.image (·⁻¹)) : Finset G) : Set G) ⊆
      (Subgroup.closure (T : Set G) : Set G) := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_union, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with rfl | hx | ⟨b, hb, rfl⟩
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure hx
    · exact Subgroup.inv_mem _ (Subgroup.subset_closure hb)
  have h := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hcard] at h
  exact h

/-- The uniform profile satisfies the rank inequality of a set of `t` of the `k` colours generating
a subgroup of order `d` in a group of order `n` (paper, proof of Proposition 2.3):
`t (n - 1) / k ≤ n - n / d`. For `t = k` this needs `d = n`. -/
theorem uniform_le_rank {n k t d : ℕ} (hn : 0 < n) (hk : 0 < k) (hd : d ∣ n)
    (hdt : 2 * t + 1 ≤ d) (htk : t < k ∨ (t = k ∧ d = n)) :
    (t : ℝ) * ((n : ℝ) - 1) / k ≤ (n : ℝ) - (n / d : ℕ) := by
  obtain ⟨m, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right hn
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Nat.mul_div_cancel_left m hd0, div_le_iff₀ hkR]
  push_cast
  have hdR : (2 : ℝ) * t + 1 ≤ d := by exact_mod_cast hdt
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  rcases htk with h | ⟨h1, h2⟩
  · have hk1 : (t : ℝ) + 1 ≤ k := by exact_mod_cast h
    have ha : ((d : ℝ) - 1) * m * (t + 1) ≤ ((d : ℝ) - 1) * m * k :=
      mul_le_mul_of_nonneg_left hk1 (mul_nonneg (by linarith) (by linarith))
    have hb : (0 : ℝ) ≤ m * ((d : ℝ) - 1 - t) := mul_nonneg (by linarith) (by linarith)
    nlinarith [ha, hb]
  · have hm1 : m = 1 := by
      have h3 : d * 1 = d * m := by rw [mul_one]; exact h2
      exact (Nat.eq_of_mul_eq_mul_left hd0 h3).symm
    subst hm1
    subst h1
    push_cast
    linarith

/-! ### Leaves for the profile polytope

In the following lemmas `R` is a set of colour representatives (pairwise non-inverse), the colour
index type is `↥R`, an ordering is a list `l : List R` listing every colour once, and the profile
of a path is `fun i : R => labelCount {(i : G)} path`. The ambient subgroup is
`Subgroup.closure (R : Set G)`. -/

/-- A colour and its inverse have the same count. -/
theorem labelCount_singleton_inv {G : Type*} [Group G] (s : G) (l : List G) :
    labelCount {s⁻¹} l = labelCount {s} l := by
  classical
  unfold labelCount
  refine List.countP_congr fun xy _ => ?_
  simp only [decide_eq_true_eq, Set.mem_singleton_iff]
  rw [show xy.2⁻¹ * xy.1 = (xy.1⁻¹ * xy.2)⁻¹ by group, inv_inj, inv_eq_iff_eq_inv, or_comm]

/-- Every enumeration of a finite type is the image of the standard one under a permutation. -/
theorem exists_perm_of_nodup {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    (hfull : l.toFinset = Finset.univ) : ∃ σ : Equiv.Perm ι, l = Finset.univ.toList.map σ := by
  have hlen : (Finset.univ : Finset ι).toList.length = l.length := by
    rw [Finset.length_toList, ← List.toFinset_card_of_nodup hl, hfull]
  have hmem : ∀ x : ι, x ∈ (Finset.univ : Finset ι).toList := fun x =>
    Finset.mem_toList.mpr (Finset.mem_univ x)
  have hidx : ∀ x : ι, (Finset.univ : Finset ι).toList.idxOf x < l.length := fun x => by
    rw [← hlen]
    exact List.idxOf_lt_length_of_mem (hmem x)
  let f : ι → ι := fun x => l[(Finset.univ : Finset ι).toList.idxOf x]'(hidx x)
  have hinj : Function.Injective f := by
    intro x y hxy
    exact (List.idxOf_inj (hmem x)).mp ((hl.getElem_inj_iff).mp hxy)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
  refine List.ext_getElem (by rw [List.length_map, hlen]) fun i h1 h2 => ?_
  simp only [List.getElem_map, Equiv.ofBijective_apply, f]
  congr 1
  exact ((Finset.nodup_toList _).idxOf_getElem i _).symm

/-- The entries of an ordering of all colours are the elements of `R`. -/
private theorem setOf_mem_map_val {G : Type*} [DecidableEq G] (R : Finset G) (l : List R)
    (hfull : l.toFinset = Finset.univ) : {c | c ∈ l.map Subtype.val} = (R : Set G) := by
  ext c
  simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_coe]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact i.2
  · intro hc
    refine ⟨⟨c, hc⟩, ?_, rfl⟩
    rw [← List.mem_toFinset, hfull]
    exact Finset.mem_univ _

/-- An ordering of all colours generates `closure R`. -/
theorem span_map_val_eq {G : Type*} [Group G] [DecidableEq G] (R : Finset G) (l : List R)
    (hfull : l.toFinset = Finset.univ) :
    span (l.map Subtype.val) = Subgroup.closure (R : Set G) := by
  rw [span, setOf_mem_map_val R l hfull]

/-- The counts of a set of colours add up to the count of the set. -/
private theorem sum_labelCount_eq {G : Type*} [Group G] [DecidableEq G] (R : Finset G)
    (hR : ∀ a ∈ R, ∀ b ∈ R, a ≠ b⁻¹) (T : Finset R) (path : List G) :
    ∑ i ∈ T, labelCount {(i : G)} path =
      labelCount ((fun i : R => (i : G)) '' (T : Set R)) path := by
  have h : ∀ a ∈ T.image (fun i : R => (i : G)), ∀ b ∈ T.image (fun i : R => (i : G)),
      a ≠ b → a ≠ b⁻¹ := by
    intro a ha b hb _
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hb
    exact hR _ a'.2 _ b'.2
  rw [← Finset.coe_image, labelCount_finset_eq_sum _ h,
    Finset.sum_image fun a _ b _ hab => Subtype.ext hab]

/-- The profile of a Hamiltonian list sums to `n - 1`. -/
theorem profile_sum_eq {G : Type*} [Group G] [Finite G] [DecidableEq G] (R : Finset G)
    (hR : ∀ a ∈ R, ∀ b ∈ R, a ≠ b⁻¹) (l : List R) (hfull : l.toFinset = Finset.univ)
    {path : List G} (hP : PrefixPath (l.map Subtype.val) path) :
    ∑ i : R, (labelCount {(i : G)} path : ℝ) =
      (Nat.card (Subgroup.closure (R : Set G)) : ℝ) - 1 := by
  have h := hP.1.labelCount_self
  rw [setOf_mem_map_val R l hfull, span_map_val_eq R l hfull,
    labelCount_finset_eq_sum R (fun a ha b hb _ => hR a ha b hb),
    ← Finset.sum_coe_sort R (fun c => labelCount {c} path)] at h
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

/-- The rank inequalities (paper, Lemma 2.2) for the profile of a Hamiltonian list. -/
theorem profile_sum_le {G : Type*} [Group G] [Finite G] [DecidableEq G] (R : Finset G)
    (hR : ∀ a ∈ R, ∀ b ∈ R, a ≠ b⁻¹) (l : List R) (hfull : l.toFinset = Finset.univ)
    {path : List G} (hP : PrefixPath (l.map Subtype.val) path) (T : Finset R) :
    ∑ i ∈ T, (labelCount {(i : G)} path : ℝ) ≤
      (Nat.card (Subgroup.closure (R : Set G)) : ℝ) -
        ((Subgroup.closure ((fun i : R => (i : G)) '' (T : Set R))).relIndex
          (Subgroup.closure (R : Set G)) : ℝ) := by
  have h := hP.1.labelCount_add_relIndex_le ((fun i : R => (i : G)) '' (T : Set R))
  rw [span_map_val_eq R l hfull, ← sum_labelCount_eq R hR T path] at h
  rw [le_sub_iff_add_le]
  exact_mod_cast h

/-- A prefix path saturates the rank inequality of every prefix of its ordering. -/
theorem profile_prefix_eq {G : Type*} [Group G] [Finite G] [DecidableEq G] (R : Finset G)
    (hR : ∀ a ∈ R, ∀ b ∈ R, a ≠ b⁻¹) (l : List R) (hl : l.Nodup)
    (hfull : l.toFinset = Finset.univ) {path : List G}
    (hP : PrefixPath (l.map Subtype.val) path) (t : List R) (ht : t <+: l) :
    ∑ i ∈ t.toFinset, (labelCount {(i : G)} path : ℝ) =
      (Nat.card (Subgroup.closure (R : Set G)) : ℝ) -
        ((Subgroup.closure ((fun i : R => (i : G)) '' (t.toFinset : Set R))).relIndex
          (Subgroup.closure (R : Set G)) : ℝ) := by
  have hj : t.length ≤ (l.map Subtype.val).length := by
    rw [List.length_map]
    exact ht.length_le
  have h := hP.2 t.length hj
  have ht' : (l.map Subtype.val).take t.length = t.map Subtype.val := by
    rw [← List.map_take, ← List.prefix_iff_eq_take.mp ht]
  have hset : {c | c ∈ t.map Subtype.val} = (fun i : R => (i : G)) '' (t.toFinset : Set R) := by
    ext c
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
  rw [ht', span_map_val_eq R l hfull] at h
  unfold span at h
  rw [hset, ← sum_labelCount_eq R hR t.toFinset path] at h
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

/-- The uniform profile satisfies every rank inequality (paper, proof of Proposition 2.3);
from `uniform_le_rank` and `two_mul_card_add_one_le_card_closure`. -/
theorem uniform_sum_le_rank {G : Type*} [Group G] [Finite G] [DecidableEq G] (R : Finset G)
    (h1 : ∀ c ∈ R, c ≠ 1) (hR : ∀ a ∈ R, ∀ b ∈ R, a ≠ b⁻¹) (T : Finset R) :
    (T.card : ℝ) * (((Nat.card (Subgroup.closure (R : Set G)) : ℝ) - 1) / R.card) ≤
      (Nat.card (Subgroup.closure (R : Set G)) : ℝ) -
        ((Subgroup.closure ((fun i : R => (i : G)) '' (T : Set R))).relIndex
          (Subgroup.closure (R : Set G)) : ℝ) := by
  have hKH : Subgroup.closure ((fun i : R => (i : G)) '' (T : Set R)) ≤
      Subgroup.closure (R : Set G) :=
    Subgroup.closure_mono (by rintro _ ⟨i, -, rfl⟩; exact i.2)
  have hmul : Nat.card (Subgroup.closure ((fun i : R => (i : G)) '' (T : Set R))) *
      (Subgroup.closure ((fun i : R => (i : G)) '' (T : Set R))).relIndex
        (Subgroup.closure (R : Set G)) = Nat.card (Subgroup.closure (R : Set G)) := by
    have h := Subgroup.relIndex_mul_relIndex ⊥ _ _ bot_le hKH
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at h
    exact h
  have hKpos : 0 < Nat.card (Subgroup.closure ((fun i : R => (i : G)) '' (T : Set R))) :=
    Nat.card_pos
  have hHpos : 0 < Nat.card (Subgroup.closure (R : Set G)) := Nat.card_pos
  by_cases hk : R.card = 0
  · rw [hk, Nat.cast_zero, div_zero, mul_zero, sub_nonneg]
    exact_mod_cast Nat.le_of_dvd hHpos (Dvd.intro_left _ hmul)
  · have hcardK : 2 * T.card + 1 ≤
        Nat.card (Subgroup.closure ((fun i : R => (i : G)) '' (T : Set R))) := by
      have h := two_mul_card_add_one_le_card_closure (T.image (fun i : R => (i : G)))
        (fun c hc => by
          obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hc
          exact h1 _ c'.2)
        (fun a ha b hb => by
          obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hb
          exact hR _ a'.2 _ b'.2)
      rwa [Finset.card_image_of_injective _ Subtype.val_injective, Finset.coe_image] at h
    have htk : T.card < R.card ∨ (T.card = R.card ∧
        Nat.card (Subgroup.closure ((fun i : R => (i : G)) '' (T : Set R))) =
          Nat.card (Subgroup.closure (R : Set G))) := by
      have hle : T.card ≤ R.card := by
        have h := Finset.card_le_univ T
        rwa [Fintype.card_coe] at h
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        have hT : T = Finset.univ := (Finset.card_eq_iff_eq_univ T).mp (by
          rw [heq, Fintype.card_coe])
        have himg : (fun i : R => (i : G)) '' (T : Set R) = (R : Set G) := by
          rw [hT, Finset.coe_univ, Set.image_univ]
          exact Subtype.range_coe
        rw [himg]
    have h := uniform_le_rank hHpos (Nat.pos_of_ne_zero hk) (Dvd.intro _ hmul) hcardK htk
    rw [← hmul, Nat.mul_div_cancel_left _ hKpos, hmul, mul_div_assoc] at h
    exact h

/-- **Fair mixture of prefix paths** (paper, Proposition 2.3, before averaging). This form is
more general than the three theorems of `Solution.lean` need: `S` need not generate `G`, the paths
are Hamiltonian lists of `closure S`, each of them prefix-saturating for some ordering of elements
of `S \ {1}` that generates `closure S`. The common colour count `t` is chosen by the lemma (for
`S ⊆ {1}` there is no colour and any positive `t` works). -/
theorem exists_fair_prefix_mixture {G : Type} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    (S : Set G)
    (h : ∀ cs : List G, (∀ c ∈ cs, c ∈ S ∧ c ≠ 1) → ∃ l, PrefixPath cs l) :
    ∃ (κ : Type) (_ : Fintype κ) (path : κ → List G) (w : κ → ℚ) (t : ℚ),
      (∀ k, ∃ cs : List G, (∀ c ∈ cs, c ∈ S ∧ c ≠ 1) ∧ span cs = Subgroup.closure S ∧
        PrefixPath cs (path k)) ∧
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ 0 < t ∧
      ∀ s ∈ S, s ≠ 1 → ∑ k, w k * (labelCount {s} (path k) : ℚ) = t := by
  classical
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_colourReps hodd S
  have hclos := closure_colourReps hR1 hR2
  let ord : Equiv.Perm R → List R := fun σ => Finset.univ.toList.map σ
  have hord_nodup : ∀ σ, (ord σ).Nodup := fun σ => (Finset.nodup_toList _).map σ.injective
  have hord_full : ∀ σ, (ord σ).toFinset = Finset.univ := by
    intro σ
    ext i
    simp only [ord, List.mem_toFinset, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
      iff_true]
    exact ⟨σ.symm i, by simp⟩
  have hcs : ∀ σ, ∀ c ∈ (ord σ).map Subtype.val, c ∈ S ∧ c ≠ 1 := by
    intro σ c hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    exact hR1 i i.2
  choose path hpath using fun σ => h _ (hcs σ)
  have hspan : ∀ σ, span ((ord σ).map Subtype.val) = Subgroup.closure S := fun σ =>
    (span_map_val_eq R _ (hord_full σ)).trans hclos
  rcases R.eq_empty_or_nonempty with hRe | hRne
  · refine ⟨Unit, inferInstance, fun _ => path 1, fun _ => 1, 1,
      fun _ => ⟨_, hcs 1, hspan 1, hpath 1⟩, fun _ => zero_le_one, by simp, one_pos,
      fun s hs hs1 => ?_⟩
    rcases hR2 s hs hs1 with hsR | hsR <;> simp [hRe] at hsR
  · have hcard3 : 2 * R.card + 1 ≤ Nat.card (Subgroup.closure (R : Set G)) :=
      two_mul_card_add_one_le_card_closure R (fun c hc => (hR1 c hc).2) hR3
    have hRpos : 0 < R.card := hRne.card_pos
    let x : Equiv.Perm R → R → ℚ := fun σ i => (labelCount {(i : G)} (path σ) : ℚ)
    let y : R → ℚ := fun _ => ((Nat.card (Subgroup.closure (R : Set G)) : ℚ) - 1) / R.card
    have hmem : (fun i => (y i : ℝ)) ∈
        convexHull ℝ (Set.range fun σ => fun i => (x σ i : ℝ)) := by
      rw [convexHull_eq_prefixPolytope (Set.range fun σ => fun i => (x σ i : ℝ))
        (Set.finite_range _)
        (fun T : Finset R => (Nat.card (Subgroup.closure (R : Set G)) : ℝ) -
          ((Subgroup.closure ((fun i : R => (i : G)) '' (T : Set R))).relIndex
            (Subgroup.closure (R : Set G)) : ℝ))
        ((Nat.card (Subgroup.closure (R : Set G)) : ℝ) - 1) ?_ ?_]
      · have hn3 : (3 : ℝ) ≤ (Nat.card (Subgroup.closure (R : Set G)) : ℝ) := by
          have : 3 ≤ Nat.card (Subgroup.closure (R : Set G)) := by omega
          exact_mod_cast this
        have hk : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hRpos
        refine ⟨fun i => ?_, ?_, fun T => ?_⟩
        · simp only [y]
          push_cast
          exact div_nonneg (by linarith) hk.le
        · simp only [y]
          push_cast
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          field_simp
        · simp only [y]
          push_cast
          rw [Finset.sum_const, nsmul_eq_mul]
          exact uniform_sum_le_rank R (fun c hc => (hR1 c hc).2) hR3 T
      · rintro z ⟨σ, rfl⟩
        refine ⟨fun i => ?_, ?_, fun T => ?_⟩
        · simp only [x, Rat.cast_natCast]
          exact Nat.cast_nonneg _
        · simp only [x, Rat.cast_natCast]
          exact profile_sum_eq R hR3 _ (hord_full σ) (hpath σ)
        · simp only [x, Rat.cast_natCast]
          exact profile_sum_le R hR3 _ (hord_full σ) (hpath σ) T
      · intro l hl hfull
        obtain ⟨σ, rfl⟩ := exists_perm_of_nodup l hl hfull
        refine ⟨_, ⟨σ, rfl⟩, fun t ht => ?_⟩
        simp only [x, Rat.cast_natCast]
        exact profile_prefix_eq R hR3 _ (hord_nodup σ) (hord_full σ) (hpath σ) t ht
    obtain ⟨w, hw0, hw1, hwy⟩ := exists_rat_weights_of_mem_convexHull x y hmem
    refine ⟨Equiv.Perm R, inferInstance, path, w,
      ((Nat.card (Subgroup.closure (R : Set G)) : ℚ) - 1) / R.card,
      fun σ => ⟨_, hcs σ, hspan σ, hpath σ⟩, hw0, hw1, ?_, fun s hs hs1 => ?_⟩
    · have hn3 : (3 : ℚ) ≤ (Nat.card (Subgroup.closure (R : Set G)) : ℚ) := by
        have : 3 ≤ Nat.card (Subgroup.closure (R : Set G)) := by omega
        exact_mod_cast this
      exact div_pos (by linarith) (by exact_mod_cast hRpos)
    · rcases hR2 s hs hs1 with hsR | hsR
      · exact hwy ⟨s, hsR⟩
      · have h' := hwy ⟨s⁻¹, hsR⟩
        simp only [x, y, labelCount_singleton_inv] at h'
        exact h'

/-- **Prefix criterion** (paper, Proposition 2.3). Only orderings of elements of `S \ {1}` are
needed. -/
theorem hasFairTraversal_of_prefixPaths {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Nat.card G)) (S : Set G) (hS : Subgroup.closure S = ⊤)
    (h : ∀ cs : List G, (∀ c ∈ cs, c ∈ S ∧ c ≠ 1) → ∃ l, PrefixPath cs l) :
    HasFairTraversal (mulCayley S) := by
  obtain ⟨κ, _, path, w, t, hpath, hw, hsum, ht, hbal⟩ := exists_fair_prefix_mixture hodd S h
  refine hasFairTraversal_of_rat_weighted_paths hodd S path (fun k => ?_) w hw hsum t ht hbal
  obtain ⟨cs, hcs, hspan, hP⟩ := hpath k
  have hH := hP.1.mono (T' := S) fun x hx => (hcs x hx).1
  rw [hspan, hS] at hH
  exact hH

end FairTraversal
