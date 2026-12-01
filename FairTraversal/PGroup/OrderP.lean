module

public import FairTraversal.Deletion
public import FairTraversal.PGroup.CosetCycle

/-!
# Essential deletions of order `p` (paper, Corollary 2.13)

If deleting the colour `c` leaves a subgroup of order `p`, every other colour `a` generates the
group together with `c`, and mixing the `c`-sparse and the `a`-sparse Hamiltonian paths of
`Cay(G; {a, c})` gives a fair mixture.
-/

@[expose] public section

namespace FairTraversal

variable {G : Type} [Group G]

/-- A convex combination hitting a value between two numbers. -/
theorem exists_convex_weight {x₁ x₂ y : ℚ} (h₁ : x₁ ≤ y) (h₂ : y ≤ x₂) :
    ∃ θ : ℚ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * x₁ + (1 - θ) * x₂ = y := by
  rcases (h₁.trans h₂).lt_or_eq with hlt | heq
  · have hd : 0 < x₂ - x₁ := sub_pos.mpr hlt
    refine ⟨(x₂ - y) / (x₂ - x₁), div_nonneg (by linarith) hd.le,
      (div_le_one hd).mpr (by linarith), ?_⟩
    field_simp
    ring
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    rw [zero_mul, zero_add, sub_zero, one_mul]
    exact le_antisymm (heq ▸ h₁) h₂

/-- The arithmetic of Corollary 2.13: a path with `x` steps of one colour, where
`(p - 1) x + p ≤ n`, is below the fair share `(n - 1) / k` of that colour and above the fair share
of the other colour, for `2 ≤ k ≤ (p + 1) / 2`. -/
theorem sparse_count_bounds {p n k x : ℕ} (hp : 3 ≤ p) (hk2 : 2 ≤ k) (hkp : 2 * k ≤ p + 1)
    (hx : (p - 1) * x + p ≤ n) :
    (x : ℚ) ≤ ((n : ℚ) - 1) / k ∧ ((n : ℚ) - 1) / k ≤ (n : ℚ) - 1 - x := by
  have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hk2' : (2 : ℚ) ≤ k := by exact_mod_cast hk2
  have hkp' : 2 * (k : ℚ) ≤ p + 1 := by exact_mod_cast hkp
  have hx' : ((p : ℚ) - 1) * x + p ≤ n := by
    have h := (Nat.cast_le (α := ℚ)).mpr hx
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h
    exact h
  have hx0 : (0 : ℚ) ≤ x := Nat.cast_nonneg _
  have hk0 : (0 : ℚ) < k := by linarith
  have h2x : 2 * (x : ℚ) ≤ n - 1 := by nlinarith
  constructor
  · rw [le_div_iff₀ hk0]
    have A : 2 * (k : ℚ) * (((p : ℚ) - 1) * x) ≤ (p + 1) * (((p : ℚ) - 1) * x) :=
      mul_le_mul_of_nonneg_right hkp' (mul_nonneg (by linarith) hx0)
    have B : ((p : ℚ) + 1) * (((p : ℚ) - 1) * x) ≤ (p + 1) * (n - p) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hn : (p : ℚ) ≤ n := by nlinarith
    have C : ((p : ℚ) + 1) * (n - p) ≤ 2 * (p - 1) * (n - 1) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ p - 3) (by linarith : (0 : ℚ) ≤ n)]
    have D : 2 * ((p : ℚ) - 1) * (x * k) ≤ 2 * (p - 1) * (n - 1) := by nlinarith
    exact le_of_mul_le_mul_left D (by linarith)
  · rw [div_le_iff₀ hk0]
    nlinarith [mul_le_mul_of_nonneg_left h2x hk0.le,
      mul_nonneg (by linarith : (0 : ℚ) ≤ k - 2) (by linarith : (0 : ℚ) ≤ n - 1)]

/-- A Hamiltonian list of `G` with labels in `{a, c}` has `|G| - 1` steps, each of colour `a` or
of colour `c` (`a ≠ c`, `a ≠ c⁻¹`). -/
theorem labelCount_pair_add [Finite G] {a c : G} (hac : a ≠ c) (hac' : a ≠ c⁻¹) {l : List G}
    (h : IsHamList {a, c} ⊤ l) : labelCount {a} l + labelCount {c} l + 1 = Nat.card G := by
  classical
  have h1 := h.labelCount_self
  rw [Subgroup.card_top] at h1
  have e : ({a, c} : Set G) = (({a, c} : Finset G) : Set G) := by simp
  rw [e, labelCount_finset_eq_sum _ ?_, Finset.sum_pair hac] at h1
  · exact h1
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hac'
    · intro e'
      exact hac' (by rw [e', inv_inv])
    · exact absurd rfl hxy

/-- For one colour `a` of the deleted set: a two-path mixture of `Cay(G; {a, c})` with expected
count `(n - 1) / k` on `c` and the rest on `a`. -/
theorem exists_pair_mixture [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hG : IsPGroup p G)
    (hnc : ¬ IsCyclic G) {a c : G} (hac : Subgroup.closure ({a, c} : Set G) = ⊤) {k : ℕ}
    (hk2 : 2 ≤ k) (hkp : 2 * k ≤ p + 1) :
    ∃ (l₁ l₂ : List G) (θ : ℚ), IsHamList {a, c} ⊤ l₁ ∧ IsHamList {a, c} ⊤ l₂ ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      θ * labelCount {c} l₁ + (1 - θ) * labelCount {c} l₂ = ((Nat.card G : ℚ) - 1) / k ∧
      θ * labelCount {a} l₁ + (1 - θ) * labelCount {a} l₂ =
        ((Nat.card G : ℚ) - 1) * (k - 1) / k := by
  have hpp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := lt_of_le_of_ne hpp.two_le (Ne.symm hp2)
  have hcyc : ∀ g : G, ({a, c} : Set G) ⊆ Subgroup.zpowers g → False := by
    intro g hsub
    refine hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, top_le_iff.mp ?_⟩)
    rw [← hac]
    exact (Subgroup.closure_le _).mpr hsub
  have hac1 : a ≠ c := by
    intro h
    refine hcyc a fun x hx => ?_
    rcases hx with rfl | hx
    · exact Subgroup.mem_zpowers _
    · rw [Set.mem_singleton_iff.mp hx, ← h]
      exact Subgroup.mem_zpowers _
  have hac2 : a ≠ c⁻¹ := by
    intro h
    refine hcyc c fun x hx => ?_
    rcases hx with rfl | hx
    · rw [h]
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
    · rw [Set.mem_singleton_iff.mp hx]
      exact Subgroup.mem_zpowers _
  obtain ⟨l₁, h₁, hb₁⟩ := exists_sparse_path hG hnc a c hac
  obtain ⟨l₂, h₂, hb₂⟩ := exists_sparse_path hG hnc c a (by rw [Set.pair_comm]; exact hac)
  rw [Set.pair_comm] at h₂
  have e₁ := labelCount_pair_add hac1 hac2 h₁
  have e₂ := labelCount_pair_add hac1 hac2 h₂
  have hk0 : (k : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ k := by exact_mod_cast hk2
    linarith
  have e₁' : (labelCount {a} l₁ : ℚ) = (Nat.card G : ℚ) - 1 - labelCount {c} l₁ := by
    have : ((labelCount {a} l₁ + labelCount {c} l₁ + 1 : ℕ) : ℚ) = (Nat.card G : ℚ) := by
      rw [e₁]
    push_cast at this
    linarith
  have e₂' : (labelCount {a} l₂ : ℚ) = (Nat.card G : ℚ) - 1 - labelCount {c} l₂ := by
    have : ((labelCount {a} l₂ + labelCount {c} l₂ + 1 : ℕ) : ℚ) = (Nat.card G : ℚ) := by
      rw [e₂]
    push_cast at this
    linarith
  have b₁ := (sparse_count_bounds hp3 hk2 hkp hb₁).1
  have b₂ := (sparse_count_bounds hp3 hk2 hkp hb₂).2
  rw [e₂'] at b₂
  obtain ⟨θ, hθ0, hθ1, hθ⟩ :=
    exists_convex_weight (x₂ := (labelCount {c} l₂ : ℚ)) b₁ (by linarith)
  refine ⟨l₁, l₂, θ, h₁, h₂, hθ0, hθ1, hθ, ?_⟩
  rw [e₁', e₂']
  have : ((Nat.card G : ℚ) - 1) * (k - 1) / k =
      ((Nat.card G : ℚ) - 1) - ((Nat.card G : ℚ) - 1) / k := by
    field_simp
  rw [this]
  linear_combination (-1 : ℚ) * hθ

/-- A nontrivial element of the deleted subgroup of order `p` generates `G` together with `c`. -/
theorem closure_pair_eq_top [Finite G] {p : ℕ} [Fact p.Prime] {S : Set G}
    (hS : Subgroup.closure S = ⊤) {c : G} (hc : c ∈ S)
    (hH : Nat.card (Subgroup.closure (S \ {c, c⁻¹})) = p) {a : G} (ha : a ∈ S \ {c, c⁻¹})
    (ha1 : a ≠ 1) : Subgroup.closure ({a, c} : Set G) = ⊤ := by
  have hpp : p.Prime := Fact.out
  have hle : Subgroup.closure ({a} : Set G) ≤ Subgroup.closure (S \ {c, c⁻¹}) :=
    Subgroup.closure_mono (Set.singleton_subset_iff.mpr ha)
  have heq : Subgroup.closure ({a} : Set G) = Subgroup.closure (S \ {c, c⁻¹}) := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    have hdvd := Subgroup.card_dvd_of_le hle
    rw [hH] at hdvd ⊢
    rcases (Nat.dvd_prime hpp).mp hdvd with h1 | h1
    · exfalso
      rw [Subgroup.card_eq_one, Subgroup.closure_eq_bot_iff, Set.singleton_subset_iff] at h1
      exact ha1 h1
    · exact h1.ge
  rw [Set.insert_eq, Subgroup.closure_union, heq, ← Subgroup.zpowers_eq_closure,
    closure_diff_sup_zpowers hc, hS]

/-- A colour that is not among the labels does not occur (**belongs in `Paths.lean`**). -/
theorem labelCount_eq_zero_of_isHamList {T : Set G} {H : Subgroup G} {l : List G}
    (h : IsHamList T H l) {s : G} (hs : s ∉ T) (hs' : s⁻¹ ∉ T) : labelCount {s} l = 0 := by
  classical
  have hch := h.2.2.2
  unfold labelCount
  clear h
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

/-- **Essential deletion of order `p`** (paper, Corollary 2.13). -/
theorem hasFairMixture_of_card_deletion_eq_prime [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) (S : Set G) (hS : Subgroup.closure S = ⊤) (c : G)
    (hc : c ∈ S) (hH : Nat.card (Subgroup.closure (S \ {c, c⁻¹})) = p) : HasFairMixture S := by
  classical
  have hpp : p.Prime := Fact.out
  have hodd : Odd (Nat.card G) := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
    rw [hn]
    exact (hpp.odd_of_ne_two hp2).pow
  obtain ⟨R, hRS, hRcov, hRinv⟩ := exists_colourReps hodd (S \ {c, c⁻¹})
  have hRne : R.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hbot : Subgroup.closure (S \ {c, c⁻¹}) = ⊥ := by
      rw [Subgroup.closure_eq_bot_iff]
      intro s hs
      by_contra hs1
      rcases hRcov s hs hs1 with h | h <;> simp [hne] at h
    rw [hbot, Subgroup.card_bot] at hH
    exact hpp.one_lt.ne hH
  have hRcard : 2 * R.card + 1 ≤ p := by
    have h1 := two_mul_card_add_one_le_card_closure R (fun a ha => (hRS a ha).2) hRinv
    have h2 : Subgroup.closure (R : Set G) ≤ Subgroup.closure (S \ {c, c⁻¹}) :=
      Subgroup.closure_mono fun a ha => (hRS a ha).1
    have h3 := Subgroup.card_le_of_le h2
    omega
  have hk2 : 2 ≤ R.card + 1 := by
    have := hRne.card_pos
    omega
  have hkp : 2 * (R.card + 1) ≤ p + 1 := by omega
  have hpair := fun a (ha : a ∈ R) => exists_pair_mixture hp2 hG hnc
    (closure_pair_eq_top hS hc hH (hRS a ha).1 (hRS a ha).2) hk2 hkp
  choose! l₁ l₂ θ h₁ h₂ hθ0 hθ1 hcc haa using hpair
  have hm : (0 : ℚ) < R.card := by exact_mod_cast hRne.card_pos
  have hm0 : (R.card : ℚ) ≠ 0 := hm.ne'
  have hm1 : (R.card : ℚ) + 1 ≠ 0 := by positivity
  have hk : ((R.card + 1 : ℕ) : ℚ) = (R.card : ℚ) + 1 := by push_cast; ring
  have hn : (1 : ℚ) < Nat.card G := by
    have h1 := Subgroup.card_le_card_group (Subgroup.closure (S \ {c, c⁻¹}))
    have h2 := hpp.one_lt
    exact_mod_cast (by omega : 1 < Nat.card G)
  have hsumF : ∀ F : ↥R × Bool → ℚ, ∑ k, F k = ∑ a : ↥R, (F (a, true) + F (a, false)) :=
    fun F => by
      rw [Fintype.sum_prod_type]
      exact Fintype.sum_congr _ _ fun a => Fintype.sum_bool _
  have key : ∀ s', (s' = c ∨ s' ∈ R) →
      ∑ a : ↥R, (θ a / (R.card : ℚ) * (labelCount {s'} (l₁ a) : ℚ) +
        (1 - θ a) / (R.card : ℚ) * (labelCount {s'} (l₂ a) : ℚ)) =
      ((Nat.card G : ℚ) - 1) / ((R.card + 1 : ℕ) : ℚ) := by
    intro s' hs'
    rcases hs' with hs' | hs'
    · subst hs'
      have hterm : ∀ a : ↥R, θ a / (R.card : ℚ) * (labelCount {s'} (l₁ a) : ℚ) +
          (1 - θ a) / (R.card : ℚ) * (labelCount {s'} (l₂ a) : ℚ) =
          ((Nat.card G : ℚ) - 1) / ((R.card + 1 : ℕ) : ℚ) / R.card := fun a => by
        rw [← hcc a a.2]
        ring
      rw [Fintype.sum_congr _ _ hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul]
      field_simp
    · rw [Finset.sum_eq_single (⟨s', hs'⟩ : ↥R)]
      · have h := haa s' hs'
        have e : θ s' / (R.card : ℚ) * (labelCount {s'} (l₁ s') : ℚ) +
            (1 - θ s') / (R.card : ℚ) * (labelCount {s'} (l₂ s') : ℚ) =
            (θ s' * (labelCount {s'} (l₁ s') : ℚ) +
              (1 - θ s') * (labelCount {s'} (l₂ s') : ℚ)) / R.card := by ring
        show θ s' / (R.card : ℚ) * (labelCount {s'} (l₁ s') : ℚ) +
            (1 - θ s') / (R.card : ℚ) * (labelCount {s'} (l₂ s') : ℚ) = _
        rw [e, h, hk]
        field_simp
        ring
      · intro a _ hne
        have hne' : (a : G) ≠ s' := fun h => hne (Subtype.ext h)
        have hsc := (hRS s' hs').1.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hsc
        have hnot1 : s' ∉ ({(a : G), c} : Set G) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun h => hne' h.symm, hsc.1⟩
        have hnot2 : s'⁻¹ ∉ ({(a : G), c} : Set G) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun h => hRinv a a.2 s' hs' h.symm, fun h => hsc.2 (inv_eq_iff_eq_inv.mp h)⟩
        rw [labelCount_eq_zero_of_isHamList (h₁ a a.2) hnot1 hnot2,
          labelCount_eq_zero_of_isHamList (h₂ a a.2) hnot1 hnot2]
        simp
      · intro h
        exact absurd (Finset.mem_univ _) h
  refine ⟨↥R × Bool, inferInstance, fun k => bif k.2 then l₁ k.1 else l₂ k.1,
    fun k => (bif k.2 then θ k.1 else 1 - θ k.1) / R.card,
    ((Nat.card G : ℚ) - 1) / ((R.card + 1 : ℕ) : ℚ), ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨a, ha⟩, b⟩
    rw [hS]
    have hsub : ({a, c} : Set G) ⊆ S :=
      Set.insert_subset (hRS a ha).1.1 (Set.singleton_subset_iff.mpr hc)
    cases b
    · exact (h₂ a ha).mono hsub
    · exact (h₁ a ha).mono hsub
  · rintro ⟨⟨a, ha⟩, b⟩
    refine div_nonneg ?_ hm.le
    cases b
    · exact sub_nonneg.mpr (hθ1 a ha)
    · exact hθ0 a ha
  · rw [hsumF]
    have hterm : ∀ a : ↥R, (bif ((a, true) : ↥R × Bool).2 then θ a else 1 - θ a) / (R.card : ℚ) +
        (bif ((a, false) : ↥R × Bool).2 then θ a else 1 - θ a) / (R.card : ℚ) =
        1 / R.card := fun a => by
      simp only [Bool.cond_true, Bool.cond_false]
      ring
    rw [Fintype.sum_congr _ _ hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul]
    field_simp
  · rw [hk]
    exact div_pos (sub_pos.mpr hn) (by positivity)
  · intro s hs hs1
    refine (hsumF _).trans ?_
    by_cases hsc : s = c
    · simpa only [Bool.cond_true, Bool.cond_false] using key s (Or.inl hsc)
    by_cases hsc' : s = c⁻¹
    · subst hsc'
      simpa only [labelCount_singleton_inv, Bool.cond_true, Bool.cond_false] using key c (Or.inl rfl)
    · have hsS' : s ∈ S \ {c, c⁻¹} := ⟨hs, by simp [hsc, hsc']⟩
      rcases hRcov s hsS' hs1 with h | h
      · simpa only [Bool.cond_true, Bool.cond_false] using key s (Or.inr h)
      · simpa only [labelCount_singleton_inv, Bool.cond_true, Bool.cond_false] using key s⁻¹ (Or.inr h)

end FairTraversal
