module

public import FairTraversal.Paths

/-!
# Coset block lifts (paper, Section 2.3)

`liftPath c Qs ηs` runs the block `Qs[ℓ]` in the left coset `g_ℓ H` and joins consecutive blocks by
a step `c ^ η_ℓ`. If the starts `g_ℓ` lie in distinct left cosets of `H` and there are
`[⟨H, c⟩ : H]` blocks, the result is a Hamiltonian list of `⟨H, c⟩` (Lemma 2.5). The lemmas are
stated for arbitrary Hamiltonian lists; `PrefixPath.liftPath` specialises them.
-/

@[expose] public section

namespace FairTraversal

variable {G : Type*} [Group G]

/-! ### Auxiliary list lemmas -/

private theorem getLastD_scanl {α β : Type*} (f : β → α → β) (b d : β) (l : List α) :
    (l.scanl f b).getLastD d = l.foldl f b := by
  induction l generalizing b d with
  | nil => simp
  | cons a l ih => rw [List.scanl_cons, List.getLastD_cons, ih, List.foldl_cons]

private theorem getLast?_eq_some_getLastD {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.getLast? = some (l.getLastD d) := by
  rw [List.getLastD_eq_getLast?]
  cases h' : l.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h') h
  | some a => rfl

private theorem ne_nil_of_head? {α : Type*} {l : List α} {a : α} (h : l.head? = some a) :
    l ≠ [] := by
  rintro rfl
  simp at h

open scoped Classical in
private theorem labelCount_cons_cons (T : Set G) (a b : G) (l : List G) :
    labelCount T (a :: b :: l) =
      (if a⁻¹ * b ∈ T ∨ b⁻¹ * a ∈ T then 1 else 0) + labelCount T (b :: l) := by
  simp only [labelCount, List.tail_cons, List.zip_cons_cons, List.countP_cons, decide_eq_true_eq]
  omega

open scoped Classical in
/-- The steps of a concatenation are the steps of the two parts and the join. -/
private theorem labelCount_append (T : Set G) {l₁ l₂ : List G} {a b : G}
    (h₁ : l₁.getLast? = some a) (h₂ : l₂.head? = some b) :
    labelCount T (l₁ ++ l₂) =
      labelCount T l₁ + labelCount T l₂ + if a⁻¹ * b ∈ T ∨ b⁻¹ * a ∈ T then 1 else 0 := by
  induction l₁ with
  | nil => simp at h₁
  | cons x l ih =>
    cases l with
    | nil =>
      cases l₂ with
      | nil => simp at h₂
      | cons y l₂ =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h₁
        simp only [List.head?_cons, Option.some.injEq] at h₂
        subst h₁ h₂
        rw [List.singleton_append, labelCount_cons_cons]
        have : labelCount T [x] = 0 := by simp [labelCount]
        omega
    | cons y l =>
      rw [List.getLast?_cons_cons] at h₁
      rw [List.cons_append, List.cons_append, labelCount_cons_cons, labelCount_cons_cons,
        ← List.cons_append, ih h₁]
      omega

private theorem sum_map_add_mul {α : Type*} (f : α → ℕ) (r N : ℕ) (l : List α)
    (h : ∀ x ∈ l, f x + r = N) : (l.map f).sum + r * l.length = l.length * N := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, List.length_cons, mul_add, add_mul, mul_one, one_mul]
    omega

/-! ### Starts -/

theorem length_liftStarts (c : G) (ds : List G) (ηs : List ℤˣ) :
    (liftStarts c ds ηs).length = min ds.length ηs.length + 1 := by
  simp [liftStarts]

/-- The last displacement is not used by the starts. -/
theorem liftStarts_append_singleton (c : G) (ds : List G) (d : G) (ηs : List ℤˣ)
    (h : ds.length = ηs.length) : liftStarts c (ds ++ [d]) ηs = liftStarts c ds ηs := by
  have hz : (ds ++ [d]).zip ηs = ds.zip ηs := by
    conv_lhs => rw [← List.append_nil ηs]
    rw [List.zip_append h, List.zip_nil_right, List.append_nil]
  rw [liftStarts, hz, liftStarts]

private theorem scanl_signed (c δ : G) (ηs : List ℤˣ) (a : G) :
    ((ηs.map fun η => δ ^ ((η : ℤˣ) : ℤ)).zip ηs).scanl
        (fun g dη => g * dη.1 * c ^ ((dη.2 : ℤˣ) : ℤ)) a =
      ηs.scanl (fun g η => g * if η = 1 then δ * c else δ⁻¹ * c⁻¹) a := by
  induction ηs generalizing a with
  | nil => simp
  | cons η ηs ih =>
    rw [List.map_cons, List.zip_cons_cons, List.scanl_cons, List.scanl_cons, ih]
    congr 2
    rcases Int.units_eq_one_or η with rfl | rfl
    · simp [mul_assoc]
    · have : (-1 : ℤˣ) ≠ 1 := by decide
      simp [this, mul_assoc]

/-- With displacement `δ ^ η` before a join `c ^ η`, the starts are the partial products of the
transitions `δ * c` and `δ⁻¹ * c⁻¹`. -/
theorem liftStarts_signed (c δ : G) (ηs : List ℤˣ) :
    liftStarts c (ηs.map fun η => δ ^ ((η : ℤˣ) : ℤ)) ηs =
      ηs.scanl (fun g η => g * if η = 1 then δ * c else δ⁻¹ * c⁻¹) 1 :=
  scanl_signed c δ ηs 1

private theorem scanl_step_mem (K : Subgroup G) {c : G} (hc : c ∈ K) (l : List (G × ℤˣ)) (a : G)
    (ha : a ∈ K) (hl : ∀ p ∈ l, p.1 ∈ K) :
    ∀ g ∈ l.scanl (fun g dη => g * dη.1 * c ^ ((dη.2 : ℤˣ) : ℤ)) a, g ∈ K := by
  induction l generalizing a with
  | nil =>
    intro g hg
    simp only [List.scanl_nil, List.mem_singleton] at hg
    exact hg ▸ ha
  | cons p l ih =>
    intro g hg
    rw [List.scanl_cons, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ha
    · exact ih _ (K.mul_mem (K.mul_mem ha (hl p (by simp))) (K.zpow_mem hc _))
        (fun q hq => hl q (by simp [hq])) g hg

theorem liftStarts_mem (K : Subgroup G) {c : G} (hc : c ∈ K) {ds : List G}
    (hds : ∀ d ∈ ds, d ∈ K) (ηs : List ℤˣ) : ∀ g ∈ liftStarts c ds ηs, g ∈ K :=
  scanl_step_mem K hc _ 1 K.one_mem fun p hp => hds p.1 (List.of_mem_zip hp).1

theorem getLastD_liftStarts_mem (K : Subgroup G) {c : G} (hc : c ∈ K) {ds : List G}
    (hds : ∀ d ∈ ds, d ∈ K) (ηs : List ℤˣ) : (liftStarts c ds ηs).getLastD 1 ∈ K := by
  have hne : liftStarts c ds ηs ≠ [] := by
    intro h
    have := length_liftStarts c ds ηs
    rw [h] at this
    simp at this
  exact liftStarts_mem K hc hds ηs _
    (List.mem_of_getLast? (getLast?_eq_some_getLastD hne 1))

private theorem map_foldl_step {A : Type*} [AddCommGroup A] (K : Subgroup G) (f : G → A)
    (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x + f y) {c : G} (hc : c ∈ K) (l : List (G × ℤˣ))
    (a : G) (ha : a ∈ K) (hl : ∀ p ∈ l, p.1 ∈ K) :
    f (l.foldl (fun g dη => g * dη.1 * c ^ ((dη.2 : ℤˣ) : ℤ)) a) =
      f a + (l.map fun dη => f dη.1 + ((dη.2 : ℤˣ) : ℤ) • f c).sum := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have h1 : f 1 = 0 := by simpa using hf 1 K.one_mem 1 K.one_mem
    have hinv : f c⁻¹ = -f c := by
      have := hf c hc c⁻¹ (K.inv_mem hc)
      rw [mul_inv_cancel, h1] at this
      exact eq_neg_of_add_eq_zero_right this.symm
    have hcz : f (c ^ ((p.2 : ℤˣ) : ℤ)) = ((p.2 : ℤˣ) : ℤ) • f c := by
      rcases Int.units_eq_one_or p.2 with h | h <;> simp [h, hinv]
    rw [List.foldl_cons, ih _ (K.mul_mem (K.mul_mem ha hp) (K.zpow_mem hc _))
      (fun q hq => hl q (by simp [hq])), hf _ (K.mul_mem ha hp) _ (K.zpow_mem hc _), hf _ ha _ hp,
      hcz, List.map_cons, List.sum_cons]
    abel

/-- An additive functional on the starts: `f g_N = ∑ (f d_ℓ + η_ℓ • f c)`. -/
theorem map_getLastD_liftStarts {A : Type*} [AddCommGroup A] (K : Subgroup G) (f : G → A)
    (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x + f y) {c : G} (hc : c ∈ K) {ds : List G}
    (hds : ∀ d ∈ ds, d ∈ K) (ηs : List ℤˣ) :
    f ((liftStarts c ds ηs).getLastD 1) =
      ((ds.zip ηs).map fun dη => f dη.1 + ((dη.2 : ℤˣ) : ℤ) • f c).sum := by
  have h1 : f 1 = 0 := by simpa using hf 1 K.one_mem 1 K.one_mem
  rw [liftStarts, getLastD_scanl, map_foldl_step K f hf hc _ 1 K.one_mem
    (fun p hp => hds p.1 (List.of_mem_zip hp).1), h1, zero_add]

/-! ### The lift from an arbitrary start -/

/-- `liftPath` with first start `g` instead of `1`. -/
private def liftFrom (c g : G) (Qs : List (List G)) (ηs : List ℤˣ) : List G :=
  ((((Qs.map fun Q => Q.getLastD 1).zip ηs).scanl
    (fun g dη => g * dη.1 * c ^ ((dη.2 : ℤˣ) : ℤ)) g).zip Qs).flatMap fun gQ => gQ.2.map (gQ.1 * ·)

private theorem liftPath_eq_liftFrom (c : G) (Qs : List (List G)) (ηs : List ℤˣ) :
    liftPath c Qs ηs = liftFrom c 1 Qs ηs := rfl

private theorem liftFrom_singleton (c g : G) (Q : List G) :
    liftFrom c g [Q] [] = Q.map (g * ·) := by
  simp [liftFrom]

private theorem liftFrom_cons_cons (c g : G) (Q : List G) (Qs : List (List G)) (η : ℤˣ)
    (ηs : List ℤˣ) :
    liftFrom c g (Q :: Qs) (η :: ηs) =
      Q.map (g * ·) ++ liftFrom c (g * Q.getLastD 1 * c ^ ((η : ℤˣ) : ℤ)) Qs ηs := by
  simp [liftFrom]

private theorem head?_liftFrom (c g : G) {Q : List G} (Qs : List (List G)) (ηs : List ℤˣ)
    (hQ : Q.head? = some 1) : (liftFrom c g (Q :: Qs) ηs).head? = some g := by
  cases ηs with
  | nil => simp [liftFrom, hQ]
  | cons η ηs => simp [liftFrom_cons_cons, hQ]

private theorem isChain_liftFrom (R : G → G → Prop) (hR : ∀ g x y, R x y → R (g * x) (g * y))
    (c : G) (hc : ∀ (x : G) (η : ℤˣ), R x (x * c ^ ((η : ℤˣ) : ℤ))) (Qs : List (List G))
    (ηs : List ℤˣ) (g : G) (hQ : ∀ Q ∈ Qs, Q.head? = some 1 ∧ Q.IsChain R)
    (hlen : ηs.length + 1 = Qs.length) : (liftFrom c g Qs ηs).IsChain R := by
  induction Qs generalizing ηs g with
  | nil => simp at hlen
  | cons Q Qs ih =>
    have hQc : (Q.map (g * ·)).IsChain R :=
      (List.isChain_map _).2 ((hQ Q (by simp)).2.imp fun x y h => hR g x y h)
    cases ηs with
    | nil =>
      have hQs : Qs = [] := by simpa using hlen
      subst hQs
      rwa [liftFrom_singleton]
    | cons η ηs =>
      rw [liftFrom_cons_cons, List.isChain_append]
      have hlen' : ηs.length + 1 = Qs.length := by simpa using hlen
      refine ⟨hQc, ih ηs _ (fun Q' h => hQ Q' (by simp [h])) hlen', ?_⟩
      cases Qs with
      | nil => simp at hlen'
      | cons Q' Qs =>
        intro x hx y hy
        rw [head?_liftFrom c _ Qs ηs (hQ Q' (by simp)).1] at hy
        rw [List.getLast?_map,
          getLast?_eq_some_getLastD (ne_nil_of_head? (hQ Q (by simp)).1) 1] at hx
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        exact hc _ η

private theorem getLast?_liftFrom (c : G) (Qs : List (List G)) (ηs : List ℤˣ) (g : G)
    (hQ : ∀ Q ∈ Qs, Q ≠ []) (hlen : ηs.length + 1 = Qs.length) :
    (liftFrom c g Qs ηs).getLast? =
      some ((((Qs.map fun Q => Q.getLastD 1).zip ηs).foldl
        (fun g dη => g * dη.1 * c ^ ((dη.2 : ℤˣ) : ℤ)) g) * (Qs.getLastD []).getLastD 1) := by
  induction Qs generalizing ηs g with
  | nil => simp at hlen
  | cons Q Qs ih =>
    cases ηs with
    | nil =>
      have hQs : Qs = [] := by simpa using hlen
      subst hQs
      rw [liftFrom_singleton, List.getLast?_map, getLast?_eq_some_getLastD (hQ Q (by simp)) 1]
      simp
    | cons η ηs =>
      have hlen' : ηs.length + 1 = Qs.length := by simpa using hlen
      rw [liftFrom_cons_cons, List.getLast?_append, ih ηs _ (fun Q' h => hQ Q' (by simp [h])) hlen']
      cases Qs with
      | nil => simp at hlen'
      | cons Q' Qs => simp

/-- The endpoint of a lifted list is the last start times the endpoint of the last block. -/
theorem getLastD_liftPath (c : G) (Qs : List (List G)) (ηs : List ℤˣ) (hQ : ∀ Q ∈ Qs, Q ≠ [])
    (hlen : ηs.length + 1 = Qs.length) :
    (liftPath c Qs ηs).getLastD 1 =
      (liftStarts c (Qs.map fun Q => Q.getLastD 1) ηs).getLastD 1 * (Qs.getLastD []).getLastD 1 := by
  rw [List.getLastD_eq_getLast?, liftPath_eq_liftFrom, getLast?_liftFrom c Qs ηs 1 hQ hlen,
    liftStarts, getLastD_scanl, Option.getD_some]

/-- **Lemma 2.5** (coverage): the lift is a Hamiltonian list of `H ⊔ ⟨c⟩` with labels in
`insert c T`. -/
theorem IsHamList.liftPath [Finite G] {T : Set G} {H : Subgroup G} (c : G) {Qs : List (List G)}
    {ηs : List ℤˣ} (hQ : ∀ Q ∈ Qs, IsHamList T H Q) (hlen : ηs.length + 1 = Qs.length)
    (hidx : Qs.length = H.relIndex (H ⊔ Subgroup.zpowers c))
    (hdist : (liftStarts c (Qs.map fun Q => Q.getLastD 1) ηs).Pairwise fun x y => x⁻¹ * y ∉ H) :
    IsHamList (insert c T) (H ⊔ Subgroup.zpowers c) (FairTraversal.liftPath c Qs ηs) := by
  classical
  have hHK : H ≤ H ⊔ Subgroup.zpowers c := le_sup_left
  have hcK : c ∈ H ⊔ Subgroup.zpowers c :=
    (le_sup_right : Subgroup.zpowers c ≤ H ⊔ Subgroup.zpowers c) (Subgroup.mem_zpowers c)
  have hSlen : (liftStarts c (Qs.map fun Q => Q.getLastD 1) ηs).length = Qs.length := by
    rw [length_liftStarts, List.length_map]
    omega
  have hSK : ∀ g ∈ liftStarts c (Qs.map fun Q => Q.getLastD 1) ηs,
      g ∈ H ⊔ Subgroup.zpowers c := by
    refine liftStarts_mem _ hcK (fun d hd => ?_) ηs
    obtain ⟨Q, hQm, rfl⟩ := List.mem_map.1 hd
    exact hHK (hQ Q hQm).getLastD_mem
  have hL : FairTraversal.liftPath c Qs ηs =
      ((liftStarts c (Qs.map fun Q => Q.getLastD 1) ηs).zip Qs).flatMap
        fun gQ => gQ.2.map (gQ.1 * ·) := rfl
  have hmemK : ∀ x ∈ FairTraversal.liftPath c Qs ηs, x ∈ H ⊔ Subgroup.zpowers c := by
    intro x hx
    rw [hL, List.mem_flatMap] at hx
    obtain ⟨⟨g, Q⟩, hgQ, hx⟩ := hx
    obtain ⟨hg, hQm⟩ := List.of_mem_zip hgQ
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Subgroup.mul_mem _ (hSK g hg) (hHK (((hQ Q hQm).2.2.1 q).1 hq))
  have hnodup : (FairTraversal.liftPath c Qs ηs).Nodup := by
    rw [hL, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, Q⟩ hgQ
      exact (hQ Q (List.of_mem_zip hgQ).2).2.1.map (mul_right_injective g)
    · have h1 : ((liftStarts c (Qs.map fun Q => Q.getLastD 1) ηs).zip Qs).Pairwise
          fun a b => a.1⁻¹ * b.1 ∉ H := by
        refine List.Pairwise.of_map (S := fun x y => x⁻¹ * y ∉ H) Prod.fst (fun _ _ h => h) ?_
        rw [List.map_fst_zip hSlen.le]
        exact hdist
      refine h1.imp_of_mem ?_
      rintro ⟨g, Q⟩ ⟨g', Q'⟩ ha hb hab x hx hx'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q', hq', h⟩ := List.mem_map.1 hx'
      apply hab
      have hgg : g⁻¹ * g' = q * q'⁻¹ :=
        eq_mul_inv_of_mul_eq (by rw [mul_assoc, h, inv_mul_cancel_left])
      rw [hgg]
      exact H.mul_mem (((hQ Q (List.of_mem_zip ha).2).2.2.1 q).1 hq)
        (H.inv_mem (((hQ Q' (List.of_mem_zip hb).2).2.2.1 q').1 hq'))
  have hlenL : (FairTraversal.liftPath c Qs ηs).length = Qs.length * Nat.card H := by
    rw [hL, List.length_flatMap]
    have hrep : ((liftStarts c (Qs.map fun Q => Q.getLastD 1) ηs).zip Qs).map
        (fun a => (a.2.map (a.1 * ·)).length) = List.replicate Qs.length (Nat.card H) := by
      rw [List.eq_replicate_iff]
      refine ⟨by rw [List.length_map, List.length_zip, hSlen, min_self], ?_⟩
      intro b hb
      obtain ⟨⟨g, Q⟩, hgQ, rfl⟩ := List.mem_map.1 hb
      simpa using (hQ Q (List.of_mem_zip hgQ).2).length_eq
    rw [hrep, List.sum_replicate, smul_eq_mul]
  have hcard : Nat.card (H ⊔ Subgroup.zpowers c : Subgroup G) = Qs.length * Nat.card H := by
    have := Subgroup.relIndex_mul_card H (H ⊔ Subgroup.zpowers c)
    rw [inf_of_le_left hHK] at this
    rw [hidx, this]
  have hcover : ∀ x, x ∈ H ⊔ Subgroup.zpowers c → x ∈ FairTraversal.liftPath c Qs ηs := by
    have h1 : ({x | x ∈ FairTraversal.liftPath c Qs ηs} : Set G).ncard =
        (FairTraversal.liftPath c Qs ηs).length := by
      rw [← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]
    have h2 : ((H ⊔ Subgroup.zpowers c : Subgroup G) : Set G).ncard =
        Nat.card (H ⊔ Subgroup.zpowers c : Subgroup G) := (Nat.card_coe_set_eq _).symm
    have heq := Set.eq_of_subset_of_ncard_le (s := {x | x ∈ FairTraversal.liftPath c Qs ηs})
      (t := ((H ⊔ Subgroup.zpowers c : Subgroup G) : Set G)) hmemK
      (by rw [h1, h2, hlenL, hcard]) (Set.toFinite _)
    intro x hx
    have hx' : x ∈ ((H ⊔ Subgroup.zpowers c : Subgroup G) : Set G) := hx
    rw [← heq] at hx'
    exact hx'
  have hQs : Qs ≠ [] := by
    rintro rfl
    simp at hlen
  obtain ⟨Q, Qs, rfl⟩ := List.exists_cons_of_ne_nil hQs
  refine ⟨?_, hnodup, fun x => ⟨hmemK x, hcover x⟩, ?_⟩
  · rw [liftPath_eq_liftFrom, head?_liftFrom c 1 Qs ηs (hQ Q (by simp)).1]
  · rw [liftPath_eq_liftFrom]
    refine isChain_liftFrom _ (fun g x y h => ?_) c (fun x η => ?_) _ ηs 1
      (fun Q' hQ' => ⟨(hQ Q' hQ').1, (hQ Q' hQ').2.2.2.imp fun x y h => ?_⟩) hlen
    · simpa [mul_assoc] using h
    · rcases Int.units_eq_one_or η with rfl | rfl
      · left
        simp
      · right
        simp
    · exact h.imp (fun h => Set.mem_insert_of_mem _ h) fun h => Set.mem_insert_of_mem _ h

open scoped Classical in
private theorem labelCount_liftFrom (U : Set G) (c : G) (Qs : List (List G)) (ηs : List ℤˣ)
    (g : G) (hQ : ∀ Q ∈ Qs, Q.head? = some 1) (hlen : ηs.length + 1 = Qs.length) :
    labelCount U (liftFrom c g Qs ηs) =
      (Qs.map (labelCount U)).sum + if c ∈ U ∨ c⁻¹ ∈ U then ηs.length else 0 := by
  induction Qs generalizing ηs g with
  | nil => simp at hlen
  | cons Q Qs ih =>
    cases ηs with
    | nil =>
      have hQs : Qs = [] := by simpa using hlen
      subst hQs
      rw [liftFrom_singleton, labelCount_map_mul_left]
      simp
    | cons η ηs =>
      have hlen' : ηs.length + 1 = Qs.length := by simpa using hlen
      have ih' := ih ηs (g * Q.getLastD 1 * c ^ ((η : ℤˣ) : ℤ))
        (fun Q' h => hQ Q' (by simp [h])) hlen'
      cases Qs with
      | nil => simp at hlen'
      | cons Q' Qs =>
        have h₁ : (Q.map (g * ·)).getLast? = some (g * Q.getLastD 1) := by
          rw [List.getLast?_map, getLast?_eq_some_getLastD (ne_nil_of_head? (hQ Q (by simp))) 1]
          rfl
        have h₂ := head?_liftFrom c (g * Q.getLastD 1 * c ^ ((η : ℤˣ) : ℤ)) Qs ηs
          (hQ Q' (by simp))
        rw [liftFrom_cons_cons, labelCount_append U h₁ h₂, ih', labelCount_map_mul_left]
        have hiff : ((g * Q.getLastD 1)⁻¹ * (g * Q.getLastD 1 * c ^ ((η : ℤˣ) : ℤ)) ∈ U ∨
            (g * Q.getLastD 1 * c ^ ((η : ℤˣ) : ℤ))⁻¹ * (g * Q.getLastD 1) ∈ U) ↔
            (c ∈ U ∨ c⁻¹ ∈ U) := by
          rw [inv_mul_cancel_left, show (g * Q.getLastD 1 * c ^ ((η : ℤˣ) : ℤ))⁻¹ *
            (g * Q.getLastD 1) = (c ^ ((η : ℤˣ) : ℤ))⁻¹ by group]
          rcases Int.units_eq_one_or η with rfl | rfl
          · simp
          · simp [or_comm]
        simp only [hiff, List.map_cons, List.sum_cons, List.length_cons]
        split_ifs <;> omega

/-- **Lemma 2.5** (profile): the steps of the lift are the steps of the blocks and the
`ηs.length` joins, which have label `c` or `c⁻¹`. Every block must start at `1`, so that the join
from the end of block `ℓ` leads to the start `g_{ℓ+1}` of the next block. -/
theorem labelCount_liftPath (U : Set G) (c : G) {Qs : List (List G)} {ηs : List ℤˣ}
    (hQ : ∀ Q ∈ Qs, Q.head? = some 1) (hlen : ηs.length + 1 = Qs.length) :
    labelCount U (liftPath c Qs ηs) =
      (Qs.map (labelCount U)).sum + open scoped Classical in
        if c ∈ U ∨ c⁻¹ ∈ U then ηs.length else 0 :=
  labelCount_liftFrom U c Qs ηs 1 hQ hlen

/-! ### Normal lifts -/

/-- If `H` is normal in `K = H ⊔ ⟨c⟩`, then `c ^ t ∉ H` for `0 < t < [K : H]`. -/
private theorem pow_notMem_of_lt_relIndex (H : Subgroup G) (c : G)
    (hN : (H.subgroupOf (H ⊔ Subgroup.zpowers c)).Normal) {t : ℕ} (ht : 0 < t)
    (hlt : t < H.relIndex (H ⊔ Subgroup.zpowers c)) : c ^ t ∉ H := by
  intro hct
  have hcK : c ∈ H ⊔ Subgroup.zpowers c :=
    (le_sup_right : Subgroup.zpowers c ≤ H ⊔ Subgroup.zpowers c) (Subgroup.mem_zpowers c)
  let cK : ↥(H ⊔ Subgroup.zpowers c) := ⟨c, hcK⟩
  let q : ↥(H ⊔ Subgroup.zpowers c) ⧸ H.subgroupOf (H ⊔ Subgroup.zpowers c) :=
    QuotientGroup.mk cK
  let M : Subgroup ↥(H ⊔ Subgroup.zpowers c) :=
    (Subgroup.zpowers q).comap (QuotientGroup.mk' (H.subgroupOf (H ⊔ Subgroup.zpowers c)))
  have hle : H ⊔ Subgroup.zpowers c ≤ M.map (H ⊔ Subgroup.zpowers c).subtype := by
    refine sup_le (fun h hh => ?_) ((Subgroup.zpowers_le).2 ⟨cK, ?_, rfl⟩)
    · refine ⟨⟨h, le_sup_left (a := H) hh⟩, ?_, rfl⟩
      have : (QuotientGroup.mk' (H.subgroupOf (H ⊔ Subgroup.zpowers c)))
          ⟨h, le_sup_left (a := H) hh⟩ = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hh)
      change (QuotientGroup.mk' _) _ ∈ Subgroup.zpowers q
      rw [this]
      exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers q
  have hall : ∀ y : ↥(H ⊔ Subgroup.zpowers c) ⧸ H.subgroupOf (H ⊔ Subgroup.zpowers c),
      y ∈ Subgroup.zpowers q := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x', hx', hxx⟩ := hle x.2
    have : x' = x := Subtype.ext hxx
    exact this ▸ hx'
  have hord : orderOf q = H.relIndex (H ⊔ Subgroup.zpowers c) :=
    orderOf_eq_card_of_forall_mem_zpowers hall
  have hq : q ^ t = 1 := by
    change (QuotientGroup.mk (cK ^ t) : _ ⧸ H.subgroupOf (H ⊔ Subgroup.zpowers c)) = 1
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 (by simpa [cK] using hct))
  have := Nat.le_of_dvd ht (orderOf_dvd_of_pow_eq_one hq)
  omega

private theorem foldl_normal_step (H : Subgroup G) (c : G)
    (hN : (H.subgroupOf (H ⊔ Subgroup.zpowers c)).Normal) (l : List (G × ℤˣ))
    (hl : ∀ p ∈ l, p.1 ∈ H ∧ p.2 = 1) (a : G) :
    ∃ h ∈ H, l.foldl (fun g dη => g * dη.1 * c ^ ((dη.2 : ℤˣ) : ℤ)) a = a * c ^ l.length * h := by
  have hcK : c ∈ H ⊔ Subgroup.zpowers c :=
    (le_sup_right : Subgroup.zpowers c ≤ H ⊔ Subgroup.zpowers c) (Subgroup.mem_zpowers c)
  have hconj : ∀ x ∈ H ⊔ Subgroup.zpowers c, ∀ d ∈ H, x * d * x⁻¹ ∈ H := by
    intro x hx d hd
    have := hN.conj_mem ⟨d, le_sup_left (a := H) hd⟩ (Subgroup.mem_subgroupOf.2 hd) ⟨x, hx⟩
    simpa [Subgroup.mem_subgroupOf] using this
  induction l generalizing a with
  | nil => exact ⟨1, H.one_mem, by simp⟩
  | cons p l ih =>
    obtain ⟨hp1, hp2⟩ := hl p (by simp)
    obtain ⟨h, hh, hfold⟩ := ih (fun q hq => hl q (by simp [hq])) (a * p.1 * c ^ ((p.2 : ℤˣ) : ℤ))
    have hc' := hconj (c ^ (l.length + 1))⁻¹
      (Subgroup.inv_mem _ (Subgroup.pow_mem _ hcK _)) p.1 hp1
    refine ⟨(c ^ (l.length + 1))⁻¹ * p.1 * (c ^ (l.length + 1))⁻¹⁻¹ * h, H.mul_mem hc' hh, ?_⟩
    rw [List.foldl_cons, hfold, hp2]
    simp only [Units.val_one, zpow_one, List.length_cons, inv_inv, pow_succ']
    group

/-- **Lemma 2.6** (normal lift): if `H` is normal in `H ⊔ ⟨c⟩`, positive joins with arbitrary
displacements in `H` give starts in distinct cosets. -/
theorem liftStarts_pairwise_of_normal [Finite G] (H : Subgroup G) (c : G)
    (hN : (H.subgroupOf (H ⊔ Subgroup.zpowers c)).Normal) (ds : List G) (hds : ∀ d ∈ ds, d ∈ H)
    (n : ℕ) (hn : n + 1 = H.relIndex (H ⊔ Subgroup.zpowers c)) :
    (liftStarts c ds (List.replicate n 1)).Pairwise fun x y => x⁻¹ * y ∉ H := by
  have hl : ∀ p ∈ ds.zip (List.replicate n (1 : ℤˣ)), p.1 ∈ H ∧ p.2 = 1 := fun p hp =>
    ⟨hds p.1 (List.of_mem_zip hp).1, List.eq_of_mem_replicate (List.of_mem_zip hp).2⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hlen : (liftStarts c ds (List.replicate n 1)).length ≤ n + 1 := by
    rw [length_liftStarts, List.length_replicate]
    omega
  have hzl : (liftStarts c ds (List.replicate n 1)).length =
      (ds.zip (List.replicate n (1 : ℤˣ))).length + 1 := by
    simp [liftStarts]
  simp only [liftStarts, List.getElem_scanl]
  obtain ⟨hi', hhi, ei⟩ := foldl_normal_step H c hN ((ds.zip (List.replicate n 1)).take i)
    (fun p hp => hl p (List.mem_of_mem_take hp)) 1
  obtain ⟨hj', hhj, ej⟩ := foldl_normal_step H c hN ((ds.zip (List.replicate n 1)).take j)
    (fun p hp => hl p (List.mem_of_mem_take hp)) 1
  rw [ei, ej, List.length_take, List.length_take, min_eq_left (by omega), min_eq_left (by omega)]
  intro hmem
  refine pow_notMem_of_lt_relIndex H c hN (t := j - i) (by omega) (by omega) ?_
  have : c ^ (j - i) = hi' * ((1 * c ^ i * hi')⁻¹ * (1 * c ^ j * hj')) * hj'⁻¹ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [show i + k + 1 - i = k + 1 by omega, show i + k + 1 = i + (k + 1) by omega, pow_add]
    group
  rw [this]
  exact H.mul_mem (H.mul_mem hhi hmem) (H.inv_mem hhj)

/-! ### Prefix paths -/

/-- The lift of prefix paths of `cs` along a new generator `c ∉ span cs` is a prefix path of
`cs ++ [c]`. -/
theorem PrefixPath.liftPath [Finite G] {cs : List G} {c : G} (hc : c ∉ span cs)
    {Qs : List (List G)} {ηs : List ℤˣ} (hQ : ∀ Q ∈ Qs, PrefixPath cs Q)
    (hlen : ηs.length + 1 = Qs.length)
    (hidx : Qs.length = (span cs).relIndex (span cs ⊔ Subgroup.zpowers c))
    (hdist : (liftStarts c (Qs.map fun Q => Q.getLastD 1) ηs).Pairwise
      fun x y => x⁻¹ * y ∉ span cs) :
    PrefixPath (cs ++ [c]) (FairTraversal.liftPath c Qs ηs) := by
  have hH : ∀ Q ∈ Qs, IsHamList {x | x ∈ cs} (span cs) Q := fun Q h => (hQ Q h).1
  have hset : insert c {x | x ∈ cs} = {x | x ∈ cs ++ [c]} := by
    ext x
    simp [or_comm]
  have hham : IsHamList {x | x ∈ cs ++ [c]} (span (cs ++ [c]))
      (FairTraversal.liftPath c Qs ηs) := by
    rw [span_append_singleton, ← hset]
    exact IsHamList.liftPath c hH hlen hidx hdist
  refine ⟨hham, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j (cs.length + 1) with hlt | hge
  · have hj' : j ≤ cs.length := by omega
    have hsub : span (cs.take j) ≤ span cs := span_take_le cs j
    have hcU : ¬(c ∈ {x | x ∈ cs.take j} ∨ c⁻¹ ∈ {x | x ∈ cs.take j}) := by
      rintro (h | h)
      · exact hc (Subgroup.subset_closure (List.mem_of_mem_take h))
      · exact hc (inv_inv c ▸
          (span cs).inv_mem (Subgroup.subset_closure (List.mem_of_mem_take h)))
    have hcard : Nat.card (span cs ⊔ Subgroup.zpowers c : Subgroup G) =
        Qs.length * Nat.card (span cs) := by
      have := Subgroup.relIndex_mul_card (span cs) (span cs ⊔ Subgroup.zpowers c)
      rw [inf_of_le_left le_sup_left] at this
      rw [hidx, this]
    rw [List.take_append_of_le_length hj', span_append_singleton,
      labelCount_liftPath _ c (fun Q h => (hH Q h).1) hlen, ite_eq_right hcU,
      add_zero, ← Subgroup.relIndex_mul_relIndex _ _ _ hsub le_sup_left, ← hidx, hcard]
    exact sum_map_add_mul _ _ _ Qs fun Q h => (hQ Q h).2 j hj'
  · have hj' : j = (cs ++ [c]).length := le_antisymm hj (by simpa using hge)
    rw [hj', List.take_length, Subgroup.relIndex_self]
    exact hham.labelCount_self

end FairTraversal
