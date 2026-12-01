module

public import FairTraversal.Prefix
public import FairTraversal.BlockLift

/-!
# Deletion mixing (paper, Section 2.4)

* `HasFairMixture S`: a finite family of Hamiltonian lists of `closure S` with labels in `S`,
  nonnegative rational weights summing to `1`, and the same positive weighted count for every
  colour (the paper's *fair mixture*).
* `RowMixture S c`: a mixture whose weighted count is `α` on the colour of `c` and a common value
  `β > α` on every other colour (the hypothesis of Lemma 2.7).
* `LiftsAlong cs c`: the prefix-saturating profile of the ordering `cs` lifts along `c`
  (Definition 2.4), with blocks that are prefix paths of `cs`.

`hasFairMixture_of_deletion_induction` is Proposition 2.9 in the form used for order `p ^ 4`.
-/

@[expose] public section

namespace FairTraversal

open SimpleGraph

variable {G : Type} [Group G]

/-- A fair mixture of Hamiltonian lists of `closure S` (paper, Section 2.1). -/
def HasFairMixture (S : Set G) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (path : κ → List G) (w : κ → ℚ) (t : ℚ),
    (∀ k, IsHamList S (Subgroup.closure S) (path k)) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ 0 < t ∧
      ∀ s ∈ S, s ≠ 1 → ∑ k, w k * (labelCount {s} (path k) : ℚ) = t

/-- A mixture with expected count `α` on the colour of `c` and a common larger value `β` on all
other colours (paper, Lemma 2.7). -/
def RowMixture (S : Set G) (c : G) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (path : κ → List G) (w : κ → ℚ) (α β : ℚ),
    (∀ k, IsHamList S (Subgroup.closure S) (path k)) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ α < β ∧
      ∑ k, w k * (labelCount {c} (path k) : ℚ) = α ∧
      ∀ s ∈ S, s ≠ 1 → s ≠ c → s ≠ c⁻¹ → ∑ k, w k * (labelCount {s} (path k) : ℚ) = β

/-- An ordering of colour representatives: no entry is `1`, and distinct positions hold elements
that are neither equal nor inverse to each other. -/
def ColourOrdering (cs : List G) : Prop :=
  (∀ c ∈ cs, c ≠ 1) ∧ cs.Pairwise fun a b => a ≠ b ∧ a ≠ b⁻¹

/-- The prefix-saturating profile of `cs` lifts along `c` (paper, Definition 2.4): blocks `Qs`
that are prefix paths of `cs` and join signs `ηs` such that the `[⟨cs, c⟩ : ⟨cs⟩]` block starts lie
in distinct left cosets of `span cs`. -/
def LiftsAlong (cs : List G) (c : G) : Prop :=
  ∃ (Qs : List (List G)) (ηs : List ℤˣ), (∀ Q ∈ Qs, PrefixPath cs Q) ∧
    ηs.length + 1 = Qs.length ∧
    Qs.length = (span cs).relIndex (span cs ⊔ Subgroup.zpowers c) ∧
    (liftStarts c (Qs.map fun Q => Q.getLastD 1) ηs).Pairwise fun x y => x⁻¹ * y ∉ span cs

/-- A fair mixture of a generating set gives a fair traversal (paper, Lemma 2.1). -/
theorem HasFairMixture.hasFairTraversal [Fintype G] [DecidableEq G] (hodd : Odd (Nat.card G))
    {S : Set G} (hS : Subgroup.closure S = ⊤) (h : HasFairMixture S) :
    HasFairTraversal (mulCayley S) := by
  obtain ⟨κ, _, path, w, t, hpath, hw, hsum, ht, hbal⟩ := h
  refine hasFairTraversal_of_rat_weighted_paths hodd S path (fun k => ?_) w hw hsum t ht hbal
  have := hpath k
  rwa [hS] at this

/-- Colour representatives without a parity hypothesis: one element of `S \ {1}` from each inverse
pair `{s, s⁻¹}` that meets `S \ {1}` (a representative may be its own inverse). -/
theorem exists_colourReps_pairwise [Finite G] [DecidableEq G] (S : Set G) :
    ∃ R : Finset G, (∀ c ∈ R, c ∈ S ∧ c ≠ 1) ∧ (∀ s ∈ S, s ≠ 1 → s ∈ R ∨ s⁻¹ ∈ R) ∧
      ∀ a ∈ R, ∀ b ∈ R, a ≠ b → a ≠ b⁻¹ := by
  have key : ∀ F : Finset G, ∃ R : Finset G, R ⊆ F ∧
      (∀ s ∈ F, s ∈ R ∨ s⁻¹ ∈ R) ∧ ∀ a ∈ R, ∀ b ∈ R, a ≠ b → a ≠ b⁻¹ := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | insert s F hs ih =>
      obtain ⟨R, hRF, hcov, hni⟩ := ih
      by_cases hsR : s ∈ R ∨ s⁻¹ ∈ R
      · refine ⟨R, hRF.trans (Finset.subset_insert _ _), fun x hx => ?_, hni⟩
        rcases Finset.mem_insert.mp hx with hxs | hx
        · rw [hxs]
          exact hsR
        · exact hcov x hx
      · rw [not_or] at hsR
        refine ⟨insert s R, Finset.insert_subset_insert _ hRF, fun x hx => ?_,
          fun a ha b hb hab => ?_⟩
        · rcases Finset.mem_insert.mp hx with hxs | hx
          · rw [hxs]
            exact Or.inl (Finset.mem_insert_self _ _)
          · exact (hcov x hx).imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)
        · rcases Finset.mem_insert.mp ha with has | ha <;>
            rcases Finset.mem_insert.mp hb with hbs | hb
          · exact absurd (has.trans hbs.symm) hab
          · intro h
            refine hsR.2 ?_
            rw [← has, h, inv_inv]
            exact hb
          · intro h
            refine hsR.2 ?_
            rw [← hbs, ← h]
            exact ha
          · exact hni a ha b hb hab
  obtain ⟨R, hRF, hcov, hni⟩ := key (S.toFinite.toFinset.erase 1)
  refine ⟨R, fun c hc => ?_, fun s hs hs1 => hcov s ?_, hni⟩
  · have h := Finset.mem_erase.mp (hRF hc)
    exact ⟨(Set.Finite.mem_toFinset _).mp h.2, h.1⟩
  · exact Finset.mem_erase.mpr ⟨hs1, (Set.Finite.mem_toFinset _).mpr hs⟩

/-- If `S` has a single colour, the colour of `i`, every Hamiltonian list of `closure S` has a step
of that colour. -/
theorem labelCount_pos_of_single_colour [Finite G] {S : Set G} {i : G} (hi : i ∈ S) (hi1 : i ≠ 1)
    (hcov : ∀ s ∈ S, s ≠ 1 → s = i ∨ s⁻¹ = i) {l : List G}
    (hl : IsHamList S (Subgroup.closure S) l) : 0 < labelCount {i} l := by
  have aux : ∀ l : List G, l.Nodup → (l.IsChain fun x y => x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S) →
      l.IsChain fun x y => x⁻¹ * y ∈ ({i} : Set G) ∨ y⁻¹ * x ∈ ({i} : Set G) := by
    intro l
    induction l with
    | nil => exact fun _ _ => List.isChain_nil
    | cons a l ih =>
      intro hnd hch
      cases l with
      | nil => exact List.isChain_singleton _
      | cons b l =>
        rw [List.isChain_cons_cons] at hch ⊢
        have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
        refine ⟨?_, ih (List.nodup_cons.mp hnd).2 hch.2⟩
        have hne1 : a⁻¹ * b ≠ 1 := fun h => hab (inv_mul_eq_one.mp h)
        have hne2 : b⁻¹ * a ≠ 1 := fun h => hab (inv_mul_eq_one.mp h).symm
        rcases hch.1 with h | h
        · rcases hcov _ h hne1 with h' | h'
          · exact Or.inl h'
          · refine Or.inr (Set.mem_singleton_iff.mpr ?_)
            rw [← h']
            group
        · rcases hcov _ h hne2 with h' | h'
          · exact Or.inr h'
          · refine Or.inl (Set.mem_singleton_iff.mpr ?_)
            rw [← h']
            group
  have hl' : IsHamList {i} (Subgroup.closure S) l :=
    ⟨hl.1, hl.2.1, hl.2.2.1, aux l hl.2.1 hl.2.2.2⟩
  have h1 := hl'.labelCount_self
  have h2 : 1 < Nat.card (Subgroup.closure S) :=
    Finite.one_lt_card_iff_nontrivial.mpr
      ⟨⟨⟨1, Subgroup.one_mem _⟩, ⟨i, Subgroup.subset_closure hi⟩,
        fun h => hi1 (congrArg Subtype.val h).symm⟩⟩
  omega

/-- The arithmetic of deletion mixing (paper, Lemma 2.7). Row `i` has count `α i` on its own colour
and `β i > α i` on the others; the weights `u i ∝ 1 / (β i - α i)` equalise all colours, at the
level `t = (∑ u i β i - 1) / U`, which is positive as soon as there are two rows or `α > 0`. -/
theorem exists_row_mixing_weights {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (α β : ι → ℚ) (hα : ∀ i, 0 ≤ α i) (hαβ : ∀ i, α i < β i)
    (h1 : Fintype.card ι = 1 → ∀ i, 0 < α i) :
    ∃ (u : ι → ℚ) (t : ℚ), (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧ 0 < t ∧
      ∀ j, ∑ i, u i * (if i = j then α i else β i) = t := by
  have hvpos : ∀ i, 0 < 1 / (β i - α i) := fun i => one_div_pos.mpr (sub_pos.mpr (hαβ i))
  have hV : 0 < ∑ i, 1 / (β i - α i) := Finset.sum_pos (fun i _ => hvpos i) Finset.univ_nonempty
  have hvβ : ∀ i, 1 / (β i - α i) * β i = 1 + 1 / (β i - α i) * α i := fun i => by
    have : β i - α i ≠ 0 := (sub_pos.mpr (hαβ i)).ne'
    field_simp
    ring
  have hmain : ∀ j, ∑ i, 1 / (β i - α i) * (if i = j then α i else β i) =
      ∑ i, 1 / (β i - α i) * β i - 1 := fun j => by
    have hterm : ∀ i, 1 / (β i - α i) * (if i = j then α i else β i) =
        1 / (β i - α i) * β i - (if i = j then 1 else 0) := fun i => by
      split_ifs with h
      · rw [hvβ i]
        ring
      · ring
    rw [Fintype.sum_congr _ _ hterm, Finset.sum_sub_distrib]
    simp
  have hpos : 0 < ∑ i, 1 / (β i - α i) * β i - 1 := by
    have hsplit : ∑ i, 1 / (β i - α i) * β i =
        (Fintype.card ι : ℚ) + ∑ i, 1 / (β i - α i) * α i := by
      rw [Fintype.sum_congr _ _ hvβ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    have hnn : 0 ≤ ∑ i, 1 / (β i - α i) * α i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hvpos i).le (hα i)
    have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
    rw [hsplit]
    by_cases hc : Fintype.card ι = 1
    · have : 0 < ∑ i, 1 / (β i - α i) * α i :=
        Finset.sum_pos (fun i _ => mul_pos (hvpos i) (h1 hc i)) Finset.univ_nonempty
      rw [hc]
      push_cast
      linarith
    · have : (2 : ℚ) ≤ Fintype.card ι := by exact_mod_cast (by omega : 2 ≤ Fintype.card ι)
      linarith
  refine ⟨fun i => 1 / (β i - α i) / ∑ i, 1 / (β i - α i),
    (∑ i, 1 / (β i - α i) * β i - 1) / ∑ i, 1 / (β i - α i),
    fun i => div_nonneg (hvpos i).le hV.le, ?_, div_pos hpos hV, fun j => ?_⟩
  · rw [← Finset.sum_div, div_self hV.ne']
  · rw [← hmain j, Finset.sum_div]
    exact Fintype.sum_congr _ _ fun i => by ring

/-- **Deletion mixing** (paper, Lemma 2.7): row mixtures for all colours combine, with weights
`1 / (β - α)`, to a fair mixture. -/
theorem hasFairMixture_of_rows [Finite G] (S : Set G)
    (h : ∀ c ∈ S, c ≠ 1 → RowMixture S c) : HasFairMixture S := by
  classical
  by_cases hS1 : ∀ s ∈ S, s = 1
  · have hbot : Subgroup.closure S = ⊥ := (Subgroup.closure_eq_bot_iff).mpr fun s hs => hS1 s hs
    refine ⟨Unit, inferInstance, fun _ => [1], fun _ => 1, 1, fun _ => ?_, fun _ => zero_le_one,
      by simp, one_pos, fun s hs hs1 => absurd (hS1 s hs) hs1⟩
    rw [hbot]
    exact ⟨rfl, List.nodup_singleton _, fun x => by simp [Subgroup.mem_bot],
      List.isChain_singleton _⟩
  · push Not at hS1
    obtain ⟨s₀, hs₀, hs₀1⟩ := hS1
    obtain ⟨R, hRS, hRcov, hRinv⟩ := exists_colourReps_pairwise S
    have hRne : Nonempty ↥R := by
      rcases hRcov s₀ hs₀ hs₀1 with h' | h' <;> exact ⟨⟨_, h'⟩⟩
    unfold RowMixture at h
    choose κ inst path w α β hpath hw hsum hαβ hα hβ using
      fun i : ↥R => h i.1 (hRS i.1 i.2).1 (hRS i.1 i.2).2
    have hα0 : ∀ i : ↥R, 0 ≤ α i := fun i => by
      rw [← hα i]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hw _ k) (Nat.cast_nonneg _)
    have hα1 : Fintype.card ↥R = 1 → ∀ i : ↥R, 0 < α i := by
      intro hcard i
      have hcov : ∀ s ∈ S, s ≠ 1 → s = i.1 ∨ s⁻¹ = i.1 := fun s hs hs1 => by
        obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hcard
        rcases hRcov s hs hs1 with h' | h'
        · exact Or.inl (congrArg Subtype.val ((hx ⟨s, h'⟩).trans (hx i).symm))
        · exact Or.inr (congrArg Subtype.val ((hx ⟨s⁻¹, h'⟩).trans (hx i).symm))
      have h1 : (1 : ℚ) ≤ ∑ k, w i k * (labelCount {i.1} (path i k) : ℚ) := by
        rw [← hsum i]
        apply Finset.sum_le_sum
        intro k _
        have hpos := labelCount_pos_of_single_colour (hRS i.1 i.2).1 (hRS i.1 i.2).2 hcov
          (hpath i k)
        have h1 : (1 : ℚ) ≤ labelCount {i.1} (path i k) := by exact_mod_cast hpos
        calc w i k = w i k * 1 := (mul_one _).symm
          _ ≤ w i k * (labelCount {i.1} (path i k) : ℚ) :=
            mul_le_mul_of_nonneg_left h1 (hw i k)
      rw [← hα i]
      exact lt_of_lt_of_le one_pos h1
    obtain ⟨u, t, hu, husum, ht, hbal⟩ := exists_row_mixing_weights α β hα0 hαβ hα1
    refine ⟨Σ i : ↥R, κ i, inferInstance, fun x => path x.1 x.2,
      fun x => u x.1 * w x.1 x.2, t, fun x => hpath _ _,
      fun x => mul_nonneg (hu _) (hw _ _), ?_, ht, ?_⟩
    · rw [Fintype.sum_sigma, ← husum]
      refine Fintype.sum_congr _ _ fun i => ?_
      show ∑ y : κ i, u i * w i y = u i
      rw [← Finset.mul_sum, hsum i, mul_one]
    · intro s hs hs1
      obtain ⟨j, hj⟩ : ∃ j : ↥R, ∀ l, labelCount {s} l = labelCount {j.1} l := by
        rcases hRcov s hs hs1 with h' | h'
        · exact ⟨⟨s, h'⟩, fun l => rfl⟩
        · exact ⟨⟨s⁻¹, h'⟩, fun l => (labelCount_singleton_inv s l).symm⟩
      rw [Fintype.sum_sigma, ← hbal j]
      refine Fintype.sum_congr _ _ fun i => ?_
      show ∑ y : κ i, u i * w i y * (labelCount {s} (path i y) : ℚ) = _
      simp only [hj, mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
        exact hα i
      · rw [ite_eq_right hij]
        exact hβ i j.1 (hRS j.1 j.2).1 (hRS j.1 j.2).2
          (fun h' => hij (Subtype.ext h'.symm))
          (fun h' => hRinv i.1 i.2 j.1 j.2 (fun h'' => hij (Subtype.ext h'')) (by rw [h', inv_inv]))

/-- A colour that is not among the labels does not occur. -/
private theorem labelCount_eq_zero_of_isChain' {T : Set G} {s : G} (hs : s ∉ T) (hs' : s⁻¹ ∉ T)
    (l : List G) (hch : l.IsChain fun x y => x⁻¹ * y ∈ T ∨ y⁻¹ * x ∈ T) :
    labelCount {s} l = 0 := by
  classical
  unfold labelCount
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.isChain_cons_cons] at hch
      have ih' := ih hch.2
      rw [List.tail_cons] at ih'
      rw [List.tail_cons, List.zip_cons_cons, List.countP_cons, ih']
      have hne : ¬(a⁻¹ * b ∈ ({s} : Set G) ∨ b⁻¹ * a ∈ ({s} : Set G)) := by
        rintro (h | h) <;> rw [Set.mem_singleton_iff] at h
        · rcases hch.1 with h' | h'
          · exact hs (h ▸ h')
          · refine hs' ?_
            rw [← h, show (a⁻¹ * b)⁻¹ = b⁻¹ * a by group]
            exact h'
        · rcases hch.1 with h' | h'
          · refine hs' ?_
            rw [← h, show (b⁻¹ * a)⁻¹ = a⁻¹ * b by group]
            exact h'
          · exact hs (h ▸ h')
      simp only [Set.mem_singleton_iff, not_or] at hne
      simp [hne]

/-- A connected deletion gives a row with `α = 0` (paper, remark after Lemma 2.8). -/
theorem rowMixture_of_deletion (S : Set G) (c : G) (h : HasFairMixture (S \ {c, c⁻¹}))
    (hcl : Subgroup.closure (S \ {c, c⁻¹}) = Subgroup.closure S) : RowMixture S c := by
  obtain ⟨κ, _, path, w, t, hpath, hw, hsum, ht, hbal⟩ := h
  refine ⟨κ, inferInstance, path, w, 0, t, fun k => ?_, hw, hsum, ht, ?_,
    fun s hs hs1 hsc hsc' => hbal s ⟨hs, by simp [hsc, hsc']⟩ hs1⟩
  · rw [← hcl]
    exact (hpath k).mono Set.sdiff_subset
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [labelCount_eq_zero_of_isChain' (T := S \ {c, c⁻¹}) (by simp) (by simp) _
      (hpath k).2.2.2]
    simp

/-- **Deletion induction** (paper, Proposition 2.9). If every essential deletion (one that does
not generate) either settles the graph or supplies a row mixture, every generating set has a
fair mixture. -/
theorem hasFairMixture_of_deletion_induction [Finite G]
    (hstep : ∀ S : Set G, Subgroup.closure S = ⊤ → ∀ c ∈ S, c ≠ 1 →
      Subgroup.closure (S \ {c, c⁻¹}) ≠ ⊤ → HasFairMixture S ∨ RowMixture S c) :
    ∀ S : Set G, Subgroup.closure S = ⊤ → HasFairMixture S := by
  intro S
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro hS
    by_contra hno
    refine hno (hasFairMixture_of_rows S fun c hc hc1 => ?_)
    by_cases hdel : Subgroup.closure (S \ {c, c⁻¹}) = ⊤
    · refine rowMixture_of_deletion S c (ih _ ?_ _ rfl hdel) (hdel.trans hS.symm)
      rw [← hn]
      exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h hc).2 (by simp)⟩ (Set.toFinite S)
    · exact (hstep S hS c hc hc1 hdel).resolve_left hno

/-! ### Rows from lifts (paper, Lemma 2.8) -/

/-- `closure (S \ {c, c⁻¹}) ⊔ ⟨c⟩ = closure S` for `c ∈ S`. -/
theorem closure_diff_sup_zpowers {S : Set G} {c : G} (hc : c ∈ S) :
    Subgroup.closure (S \ {c, c⁻¹}) ⊔ Subgroup.zpowers c = Subgroup.closure S := by
  apply le_antisymm
  · exact sup_le (Subgroup.closure_mono Set.sdiff_subset)
      ((Subgroup.zpowers_le).mpr (Subgroup.subset_closure hc))
  · rw [Subgroup.closure_le]
    intro s hs
    by_cases h : s ∈ ({c, c⁻¹} : Set G)
    · rcases h with h | h
      · rw [h]
        exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      · rw [Set.mem_singleton_iff.mp h]
        exact Subgroup.mem_sup_right (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨hs, h⟩)

/-- Strengthening of `exists_fair_prefix_mixture` (**belongs in `Prefix.lean`**; the proof given
there already produces it): every ordering is a `ColourOrdering` that contains each colour of `S`,
and the common count is at least `1`. -/
theorem exists_fair_prefix_mixture_colourOrdering [Finite G] (hodd : Odd (Nat.card G))
    (S : Set G)
    (h : ∀ cs : List G, (∀ c ∈ cs, c ∈ S ∧ c ≠ 1) → ∃ l, PrefixPath cs l) :
    ∃ (κ : Type) (_ : Fintype κ) (path : κ → List G) (w : κ → ℚ) (t : ℚ),
      (∀ k, ∃ cs : List G, (∀ c ∈ cs, c ∈ S) ∧ ColourOrdering cs ∧
        (∀ s ∈ S, s ≠ 1 → s ∈ cs ∨ s⁻¹ ∈ cs) ∧ span cs = Subgroup.closure S ∧
        PrefixPath cs (path k)) ∧
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ 1 ≤ t ∧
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
  have hmemR : ∀ σ, ∀ c ∈ (ord σ).map Subtype.val, c ∈ R := by
    intro σ c hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    exact i.2
  have hco : ∀ σ, ColourOrdering ((ord σ).map Subtype.val) := by
    intro σ
    refine ⟨fun c hc => (hcs σ c hc).2, ?_⟩
    have hnd : ((ord σ).map Subtype.val).Nodup := (hord_nodup σ).map Subtype.val_injective
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab =>
      ⟨hab, hR3 a (hmemR σ a ha) b (hmemR σ b hb)⟩) hnd
  have hRmem : ∀ σ, ∀ x ∈ R, x ∈ (ord σ).map Subtype.val := by
    intro σ x hx
    refine List.mem_map.mpr ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [← List.mem_toFinset, hord_full σ]
    exact Finset.mem_univ _
  have hcov : ∀ σ, ∀ s ∈ S, s ≠ 1 → s ∈ (ord σ).map Subtype.val ∨
      s⁻¹ ∈ (ord σ).map Subtype.val := fun σ s hs hs1 =>
    (hR2 s hs hs1).imp (hRmem σ s) (hRmem σ s⁻¹)
  choose path hpath using fun σ => h _ (hcs σ)
  have hspan : ∀ σ, span ((ord σ).map Subtype.val) = Subgroup.closure S := fun σ =>
    (span_map_val_eq R _ (hord_full σ)).trans hclos
  rcases R.eq_empty_or_nonempty with hRe | hRne
  · refine ⟨Unit, inferInstance, fun _ => path 1, fun _ => 1, 1,
      fun _ => ⟨_, fun c hc => (hcs 1 c hc).1, hco 1, hcov 1, hspan 1, hpath 1⟩,
      fun _ => zero_le_one, by simp, le_refl _, fun s hs hs1 => ?_⟩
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
      fun σ => ⟨_, fun c hc => (hcs σ c hc).1, hco σ, hcov σ, hspan σ, hpath σ⟩, hw0, hw1, ?_,
      fun s hs hs1 => ?_⟩
    · have hk : (0 : ℚ) < (R.card : ℚ) := by exact_mod_cast hRpos
      have hn : 2 * (R.card : ℚ) + 1 ≤ (Nat.card (Subgroup.closure (R : Set G)) : ℚ) := by
        exact_mod_cast hcard3
      rw [le_div_iff₀ hk]
      linarith
    · rcases hR2 s hs hs1 with hsR | hsR
      · exact hwy ⟨s, hsR⟩
      · have h' := hwy ⟨s⁻¹, hsR⟩
        simp only [x, y, labelCount_singleton_inv] at h'
        exact h'

/-- Distinct entries of a colour ordering are not inverse to each other. -/
private theorem ColourOrdering.ne_inv' {ds : List G} (h : ColourOrdering ds) :
    ∀ a ∈ ds, ∀ b ∈ ds, a ≠ b → a ≠ b⁻¹ := by
  intro a ha b hb hab
  have hsymm : Std.Symm fun x y : G => x ≠ y ∧ x ≠ y⁻¹ :=
    ⟨fun x y h => ⟨h.1.symm, fun e => h.2 (by rw [e, inv_inv])⟩⟩
  exact (List.Pairwise.forall h.2 ha hb hab).2

/-- Appending a colour that is new and not inverse to the others adds its count. -/
private theorem labelCount_append_singleton' {ds : List G} {s : G}
    (hP : ∀ a ∈ ds ++ [s], ∀ b ∈ ds ++ [s], a ≠ b → a ≠ b⁻¹) (hs : s ∉ ds) (l : List G) :
    labelCount {x | x ∈ ds ++ [s]} l = labelCount {x | x ∈ ds} l + labelCount {s} l := by
  classical
  have e1 : {x | x ∈ ds ++ [s]} = ((insert s ds.toFinset : Finset G) : Set G) := by
    ext x
    simp [or_comm]
  have e2 : {x | x ∈ ds} = ((ds.toFinset : Finset G) : Set G) := by
    ext x
    simp
  rw [e1, e2, labelCount_finset_eq_sum _ (fun a ha b hb => hP a (by simpa [or_comm] using ha) b
      (by simpa [or_comm] using hb)),
    labelCount_finset_eq_sum _ (fun a ha b hb => hP a (by simp at ha; simp [ha]) b
      (by simp at hb; simp [hb])),
    Finset.sum_insert (by simpa using hs), add_comm]

/-- The profile of a prefix path is determined by the ordering: a prefix path `L` of `cs ++ [c]`
has `N` times the colour counts of a prefix path `Q` of `cs`, and `N - 1` steps of colour `c`,
where `N = [⟨cs, c⟩ : ⟨cs⟩]` (paper, Lemma 2.5: profile `N π + (N - 1) e_c`). -/
theorem PrefixPath.labelCount_lift [Finite G] {cs : List G} {c : G}
    (hco : ColourOrdering (cs ++ [c])) {Q L : List G} (hQ : PrefixPath cs Q)
    (hL : PrefixPath (cs ++ [c]) L) :
    (∀ s ∈ cs, labelCount {s} L =
        (span cs).relIndex (span cs ⊔ Subgroup.zpowers c) * labelCount {s} Q) ∧
      labelCount {c} L + 1 = (span cs).relIndex (span cs ⊔ Subgroup.zpowers c) := by
  have hP := hco.ne_inv'
  have hnd : cs.Nodup := (List.pairwise_append.mp hco.2).1.imp fun h => h.1
  have hcnot : c ∉ cs := fun h =>
    ((List.pairwise_append.mp hco.2).2.2 c h c (List.mem_singleton_self c)).1 rfl
  have hcard : Nat.card ↥(span cs ⊔ Subgroup.zpowers c) =
      Nat.card ↥(span cs) * (span cs).relIndex (span cs ⊔ Subgroup.zpowers c) := by
    have h := Subgroup.relIndex_mul_relIndex _ _ _ (bot_le : ⊥ ≤ span cs)
      (le_sup_left : span cs ≤ span cs ⊔ Subgroup.zpowers c)
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at h
    exact h.symm
  -- prefix counts of `L` are `N` times those of `Q`
  have hA : ∀ j ≤ cs.length, labelCount {x | x ∈ cs.take j} L =
      (span cs).relIndex (span cs ⊔ Subgroup.zpowers c) * labelCount {x | x ∈ cs.take j} Q := by
    intro j hj
    have h1 := hL.2 j (by rw [List.length_append, List.length_singleton]; omega)
    rw [List.take_append_of_le_length hj, span_append_singleton] at h1
    have h2 := hQ.2 j hj
    have h3 := Subgroup.relIndex_mul_relIndex _ _ _ (span_take_le cs j)
      (le_sup_left : span cs ≤ span cs ⊔ Subgroup.zpowers c)
    rw [← h3, hcard, ← h2, add_mul] at h1
    rw [mul_comm]
    omega
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have htake := List.take_succ_eq_append_getElem hj
    have hnot : cs[j] ∉ cs.take j := by
      intro hmem
      obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.mp hmem
      have := (hnd.getElem_inj_iff).mp he
      omega
    have hP' : ∀ a ∈ cs.take j ++ [cs[j]], ∀ b ∈ cs.take j ++ [cs[j]], a ≠ b → a ≠ b⁻¹ := by
      rw [← htake]
      exact fun a ha b hb => hP a (List.mem_append_left _ (List.mem_of_mem_take ha)) b
        (List.mem_append_left _ (List.mem_of_mem_take hb))
    have eL := labelCount_append_singleton' hP' hnot L
    have eQ := labelCount_append_singleton' hP' hnot Q
    rw [← htake] at eL eQ
    have hAj := hA j hj.le
    have hAj1 := hA (j + 1) hj
    rw [eL, eQ, mul_add, hAj] at hAj1
    omega
  · have h1 := hL.2 (cs.length + 1) (by rw [List.length_append, List.length_singleton])
    have h2 := hL.2 cs.length (by rw [List.length_append, List.length_singleton]; omega)
    rw [show cs.length + 1 = (cs ++ [c]).length by simp, List.take_length,
      Subgroup.relIndex_self] at h1
    rw [List.take_append_of_le_length le_rfl, List.take_length, span_append_singleton] at h2
    have e := labelCount_append_singleton' hP hcnot L
    rw [e, span_append_singleton] at h1
    omega

/-- Appending a new colour to a colour ordering. -/
theorem ColourOrdering.append {cs : List G} {c : G} (h : ColourOrdering cs) (hc : c ≠ 1)
    (hne : ∀ a ∈ cs, a ≠ c ∧ a ≠ c⁻¹) : ColourOrdering (cs ++ [c]) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · rcases List.mem_append.mp ha with ha | ha
    · exact h.1 a ha
    · rw [List.mem_singleton.mp ha]
      exact hc
  · rw [List.pairwise_append]
    refine ⟨h.2, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    exact hne a ha

/-- **Lift rows** (paper, Lemma 2.8). If `c ∉ H = closure (S \ {c, c⁻¹})`, prefix paths exist in
`H`, and the prefix profile of every colour ordering of `S \ {c, c⁻¹}` lifts along `c`, then `c`
has a row mixture (`α = N - 1 < β = N t`, `N = [closure S : H]`). -/
theorem rowMixture_of_liftsAlong [Finite G] (hodd : Odd (Nat.card G)) (S : Set G) (c : G)
    (hcS : c ∈ S) (hc : c ∉ Subgroup.closure (S \ {c, c⁻¹}))
    (hprefix : ∀ cs : List G, (∀ x ∈ cs, x ∈ S \ {c, c⁻¹} ∧ x ≠ 1) → ∃ l, PrefixPath cs l)
    (hlift : ∀ cs : List G, (∀ x ∈ cs, x ∈ S \ {c, c⁻¹}) → ColourOrdering cs →
      span cs = Subgroup.closure (S \ {c, c⁻¹}) → LiftsAlong cs c) :
    RowMixture S c := by
  obtain ⟨κ, _, path, w, t, hpath, hw, hsum, ht, hbal⟩ :=
    exists_fair_prefix_mixture_colourOrdering hodd (S \ {c, c⁻¹}) hprefix
  choose cs hcsS hco hcov hspan hP using hpath
  choose Qs ηs hQs hlen hidx hdist using fun k => hlift (cs k) (hcsS k) (hco k) (hspan k)
  have hsup := closure_diff_sup_zpowers hcS
  have hc1 : c ≠ 1 := fun h => hc (h ▸ Subgroup.one_mem _)
  have hck : ∀ k, c ∉ span (cs k) := fun k => by
    rw [hspan k]
    exact hc
  have hLP : ∀ k, PrefixPath (cs k ++ [c]) (liftPath c (Qs k) (ηs k)) := fun k =>
    PrefixPath.liftPath (hck k) (hQs k) (hlen k) (hidx k) (hdist k)
  have hco' : ∀ k, ColourOrdering (cs k ++ [c]) := fun k =>
    (hco k).append hc1 fun a ha => by
      have h := (hcsS k a ha).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      exact h
  have hcnt := fun k => PrefixPath.labelCount_lift (hco' k) (hP k) (hLP k)
  have hN : ∀ k, (span (cs k)).relIndex (span (cs k) ⊔ Subgroup.zpowers c) =
      (Subgroup.closure (S \ {c, c⁻¹})).relIndex (Subgroup.closure S) := fun k => by
    rw [hspan k, hsup]
  refine ⟨κ, inferInstance, fun k => liftPath c (Qs k) (ηs k), w,
    ((Subgroup.closure (S \ {c, c⁻¹})).relIndex (Subgroup.closure S) : ℚ) - 1,
    ((Subgroup.closure (S \ {c, c⁻¹})).relIndex (Subgroup.closure S) : ℚ) * t,
    fun k => ?_, hw, hsum, ?_, ?_, fun s hs hs1 hsc hsc' => ?_⟩
  · have h := (hLP k).1
    rw [span_append_singleton, hspan k, hsup] at h
    refine h.mono fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact (hcsS k x hx).1
    · rw [List.mem_singleton.mp hx]
      exact hcS
  · have hNnn : (0 : ℚ) ≤ ((Subgroup.closure (S \ {c, c⁻¹})).relIndex (Subgroup.closure S) : ℚ) :=
      Nat.cast_nonneg _
    nlinarith
  · have hk : ∀ k, (labelCount {c} (liftPath c (Qs k) (ηs k)) : ℚ) =
        ((Subgroup.closure (S \ {c, c⁻¹})).relIndex (Subgroup.closure S) : ℚ) - 1 := fun k => by
      have h := (hcnt k).2
      rw [hN k] at h
      rw [← h]
      push_cast
      ring
    simp only [hk]
    rw [← Finset.sum_mul, hsum, one_mul]
  · have hsS' : s ∈ S \ {c, c⁻¹} := ⟨hs, by simp [hsc, hsc']⟩
    have hk : ∀ k, (labelCount {s} (liftPath c (Qs k) (ηs k)) : ℚ) =
        ((Subgroup.closure (S \ {c, c⁻¹})).relIndex (Subgroup.closure S) : ℚ) *
          (labelCount {s} (path k) : ℚ) := fun k => by
      rcases hcov k s hsS' hs1 with hmem | hmem
      · have h := (hcnt k).1 s hmem
        rw [hN k] at h
        rw [h]
        push_cast
        ring
      · have h := (hcnt k).1 s⁻¹ hmem
        rw [hN k, labelCount_singleton_inv, labelCount_singleton_inv] at h
        rw [h]
        push_cast
        ring
    simp only [hk]
    rw [← hbal s hsS' hs1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **Normal lift** (paper, Lemma 2.6): if `span cs` is normal in `⟨cs, c⟩`, the profile lifts
with positive joins and one block repeated. -/
theorem liftsAlong_of_normal [Finite G] {cs : List G} {c : G} (hex : ∃ l, PrefixPath cs l)
    (hN : ((span cs).subgroupOf (span cs ⊔ Subgroup.zpowers c)).Normal) : LiftsAlong cs c := by
  obtain ⟨Q, hQ⟩ := hex
  have hNpos : 0 < (span cs).relIndex (span cs ⊔ Subgroup.zpowers c) :=
    Subgroup.index_pos (H := (span cs).subgroupOf (span cs ⊔ Subgroup.zpowers c))
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = (span cs).relIndex (span cs ⊔ Subgroup.zpowers c) :=
    ⟨_, Nat.sub_add_cancel hNpos⟩
  refine ⟨List.replicate (n + 1) Q, List.replicate n 1, fun Q' hQ' => ?_, by simp, by simp [hn],
    ?_⟩
  · rw [List.eq_of_mem_replicate hQ']
    exact hQ
  · rw [List.map_replicate]
    exact liftStarts_pairwise_of_normal (span cs) c hN _ (fun d hd => by
      rw [List.eq_of_mem_replicate hd]
      exact hQ.getLastD_mem) n hn

end FairTraversal
