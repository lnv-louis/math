module

public import FairTraversal.BlockLift

/-!
# Coset labels for lifts at index `p ^ 2` (paper, Section 4.2, Lemma 4.2)

Framework: `M` is a normal subgroup of index `p`, `c ∉ M`, `H ≤ M` is the kernel on `M` of an
additive functional `L` (so `H` is normal in `M` of index `p` and `[G : H] = p ^ 2`), and
`δ ∈ M`. A *signed word* is a list of pairs `(ε, η)` of signs; its product is
`∏ δ ^ ε * c ^ η`, the block start reached by the transitions `δ ^ ε c ^ η`.

With `f j = L (c ^ j δ c ^ (-j))` and `τ = L (c ^ p)`, the left coset of `H` containing the
product of a signed word is determined by `sweepLabel p f τ` (the paper's label
`(i, L (T ^ (-i) m))` computed by the trace formula of Lemma 4.2, with integer phases). No normal
subgroup `K` with `M / K` abelian is needed: `L` factors through the abelianisation of `M`.
-/

@[expose] public section

namespace FairTraversal

variable {G : Type*} [Group G]

/-- The integer phases before each letter: `φ₀ = 0`, `φ_{k+1} = φ_k + η_k` (one more entry than
letters). -/
def phases (ws : List (ℤˣ × ℤˣ)) : List ℤ := ws.scanl (fun φ w => φ + ((w.2 : ℤˣ) : ℤ)) 0

/-- The final phase `Φ = ∑ η`. -/
def totalPhase (ws : List (ℤˣ × ℤˣ)) : ℤ := (ws.map fun w => ((w.2 : ℤˣ) : ℤ)).sum

/-- The label `(Φ mod p, ∑ ε_k f (φ_k - Φ) + ⌊Φ / p⌋ τ)` of a signed word. -/
def sweepLabel (p : ℕ) (f : ZMod p → ZMod p) (τ : ZMod p) (ws : List (ℤˣ × ℤˣ)) :
    ZMod p × ZMod p :=
  ((totalPhase ws : ZMod p),
    ((ws.zip (phases ws)).map fun wφ =>
      ((wφ.1.1 : ℤˣ) : ℤ) • f ((wφ.2 - totalPhase ws : ℤ) : ZMod p)).sum +
      ((totalPhase ws / (p : ℤ) : ℤ) : ZMod p) * τ)

/-- The product `∏ δ ^ ε * c ^ η` of a signed word. -/
def signedProd (δ c : G) (ws : List (ℤˣ × ℤˣ)) : G :=
  (ws.map fun w => δ ^ ((w.1 : ℤˣ) : ℤ) * c ^ ((w.2 : ℤˣ) : ℤ)).prod

/-! ### Additive functionals on a subgroup -/

private theorem sl_map_one {A : Type*} [AddCommGroup A] (M : Subgroup G) (L : G → A)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) : L 1 = 0 := by
  simpa using hadd 1 M.one_mem 1 M.one_mem

private theorem sl_map_inv {A : Type*} [AddCommGroup A] (M : Subgroup G) (L : G → A)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) {x : G} (hx : x ∈ M) : L x⁻¹ = -L x := by
  have h := hadd x hx x⁻¹ (inv_mem hx)
  rw [mul_inv_cancel, sl_map_one M L hadd] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem sl_map_zpow {A : Type*} [AddCommGroup A] (M : Subgroup G) (L : G → A)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) {x : G} (hx : x ∈ M) (n : ℤ) :
    L (x ^ n) = n • L x := by
  have hnat : ∀ k : ℕ, L (x ^ k) = k • L x := by
    intro k
    induction k with
    | zero => simpa using sl_map_one M L hadd
    | succ k ih => rw [pow_succ, hadd _ (pow_mem hx k) _ hx, ih, succ_nsmul]
  cases n with
  | ofNat k => simpa using hnat k
  | negSucc k => rw [zpow_negSucc, sl_map_inv M L hadd (pow_mem hx _), hnat, negSucc_zsmul]

private theorem sl_map_conj {A : Type*} [AddCommGroup A] (M : Subgroup G) (L : G → A)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) {x y : G} (hx : x ∈ M) (hy : y ∈ M) :
    L (x * y * x⁻¹) = L y := by
  rw [hadd _ (mul_mem hx hy) _ (inv_mem hx), hadd x hx y hy, sl_map_inv M L hadd hx]
  abel

/-- An additive functional on a normal subgroup, evaluated on a conjugate of a product. -/
private theorem sl_map_conj_prod {A : Type*} [AddCommGroup A] (M : Subgroup G) [hM : M.Normal]
    (L : G → A) (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) (g : G) (l : List G)
    (hl : ∀ y ∈ l, y ∈ M) :
    L (g * l.prod * g⁻¹) = (l.map fun y => L (g * y * g⁻¹)).sum := by
  induction l with
  | nil => simpa using sl_map_one M L hadd
  | cons y l ih =>
    have hy : y ∈ M := hl y (by simp)
    have hl' : ∀ z ∈ l, z ∈ M := fun z hz => hl z (by simp [hz])
    have h1 : g * (y :: l).prod * g⁻¹ = g * y * g⁻¹ * (g * l.prod * g⁻¹) := by
      rw [List.prod_cons]
      group
    rw [h1, hadd _ (hM.conj_mem _ hy _) _ (hM.conj_mem _ (list_prod_mem hl') _), ih hl',
      List.map_cons, List.sum_cons]

/-- In a normal subgroup of index `p`, every `p`-th power lies in the subgroup. -/
private theorem sl_pow_prime_mem {p : ℕ} (M : Subgroup G) [M.Normal] (hidx : M.index = p)
    (c : G) : c ^ p ∈ M := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hidx, Subgroup.index_eq_card]
  exact pow_card_eq_one'

/-- For `c` outside a normal subgroup `M` of prime index `p`, `c ^ k ∈ M` forces `p ∣ k`. -/
private theorem sl_dvd_of_zpow_mem {p : ℕ} [hp : Fact p.Prime] (M : Subgroup G) [M.Normal]
    (hidx : M.index = p) {c : G} (hc : c ∉ M) {k : ℤ} (hk : c ^ k ∈ M) : (p : ℤ) ∣ k := by
  have h1 : (c : G ⧸ M) ^ p = 1 := by
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (sl_pow_prime_mem M hidx c)
  have h2 : (c : G ⧸ M) ≠ 1 := fun h => hc ((QuotientGroup.eq_one_iff c).mp h)
  have h3 := orderOf_eq_prime h1 h2
  rw [← h3, orderOf_dvd_iff_zpow_eq_one, ← QuotientGroup.mk_zpow]
  exact (QuotientGroup.eq_one_iff _).mpr hk

private theorem sl_scanl_eq (δ c : G) (ws : List (ℤˣ × ℤˣ)) (a : G) :
    ((ws.map fun w => δ ^ ((w.1 : ℤˣ) : ℤ)).zip (ws.map fun w => w.2)).scanl
        (fun g dη => g * dη.1 * c ^ ((dη.2 : ℤˣ) : ℤ)) a =
      ws.inits.map fun l => a * signedProd δ c l := by
  induction ws generalizing a with
  | nil => simp [signedProd]
  | cons w ws ih =>
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.scanl_cons, ih, List.inits_cons,
      List.map_cons, List.map_map]
    simp [signedProd, mul_assoc]

private theorem sl_signedProd_aux (δ c : G) (ws : List (ℤˣ × ℤˣ)) (a : ℤ) :
    c ^ a * signedProd δ c ws =
      ((ws.zip (ws.scanl (fun φ w => φ + ((w.2 : ℤˣ) : ℤ)) a)).map fun wφ =>
        c ^ wφ.2 * δ ^ ((wφ.1.1 : ℤˣ) : ℤ) * c ^ (-wφ.2)).prod * c ^ (a + totalPhase ws) := by
  induction ws generalizing a with
  | nil => simp [signedProd, totalPhase]
  | cons w ws ih =>
    have h1 : c ^ a * signedProd δ c (w :: ws) =
        c ^ a * δ ^ ((w.1 : ℤˣ) : ℤ) * c ^ (-a) *
          (c ^ (a + ((w.2 : ℤˣ) : ℤ)) * signedProd δ c ws) := by
      simp only [signedProd, List.map_cons, List.prod_cons]
      group
    have h2 : a + ((w.2 : ℤˣ) : ℤ) + totalPhase ws = a + totalPhase (w :: ws) := by
      simp [totalPhase, add_assoc]
    rw [h1, ih, List.scanl_cons, List.zip_cons_cons, List.map_cons, List.prod_cons, h2]
    simp only [mul_assoc]

/-- The starts of the lift with displacements `δ ^ ε` and joins `c ^ η` are the products of the
prefixes of the signed word (**belongs in `BlockLift.lean`**). -/
theorem liftStarts_eq_map_inits (δ c : G) (ws : List (ℤˣ × ℤˣ)) :
    liftStarts c (ws.map fun w => δ ^ ((w.1 : ℤˣ) : ℤ)) (ws.map fun w => w.2) =
      ws.inits.map (signedProd δ c) := by
  rw [liftStarts, sl_scanl_eq]
  simp

/-- Normal form of the product: all conjugates of `δ` to the left, the power of `c` to the
right. -/
theorem signedProd_eq (δ c : G) (ws : List (ℤˣ × ℤˣ)) :
    signedProd δ c ws =
      ((ws.zip (phases ws)).map fun wφ =>
        c ^ wφ.2 * δ ^ ((wφ.1.1 : ℤˣ) : ℤ) * c ^ (-wφ.2)).prod * c ^ totalPhase ws := by
  have h := sl_signedProd_aux δ c ws 0
  rw [zpow_zero, one_mul, zero_add] at h
  exact h

/-- `j ↦ L (c ^ j δ c ^ (-j))` has period `p`: conjugation by `c ^ p ∈ M` does not change an
additive functional on `M`. -/
theorem functional_conj_add_prime {p : ℕ} (M : Subgroup G) [M.Normal] {c δ : G}
    (hcp : c ^ p ∈ M) (hδ : δ ∈ M) (L : G → ZMod p)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) (j : ℤ) :
    L (c ^ (j + p) * δ * c ^ (-(j + p))) = L (c ^ j * δ * c ^ (-j)) := by
  have hM : M.Normal := inferInstance
  have key : c ^ (j + p) * δ * c ^ (-(j + (p : ℤ))) =
      c ^ j * c ^ p * (c ^ j)⁻¹ * (c ^ j * δ * (c ^ j)⁻¹) * (c ^ j * c ^ p * (c ^ j)⁻¹)⁻¹ := by
    rw [← zpow_natCast c p]
    group
  rw [key, sl_map_conj M L hadd (hM.conj_mem _ hcp _) (hM.conj_mem _ hδ _), zpow_neg]

/-- The function `f : ZMod p → ZMod p` with `f j = L (c ^ j δ c ^ (-j))` for all integers `j`. -/
theorem exists_conj_functional {p : ℕ} [NeZero p] (M : Subgroup G) [M.Normal] {c δ : G}
    (hcp : c ^ p ∈ M) (hδ : δ ∈ M) (L : G → ZMod p)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) :
    ∃ f : ZMod p → ZMod p, ∀ j : ℤ, f (j : ZMod p) = L (c ^ j * δ * c ^ (-j)) := by
  have per : ∀ a k : ℤ, L (c ^ (a + k * p) * δ * c ^ (-(a + k * p))) =
      L (c ^ a * δ * c ^ (-a)) := by
    intro a k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h := functional_conj_add_prime M hcp hδ L hadd (a + k * p)
      have e : a + ((k : ℤ) + 1) * p = a + k * p + p := by ring
      rw [e, h, ih]
    | pred k ih =>
      have h := functional_conj_add_prime M hcp hδ L hadd (a + (-(k : ℤ) - 1) * p)
      have e : a + (-(k : ℤ) - 1) * p + p = a + -(k : ℤ) * p := by ring
      rw [e] at h
      rw [← h, ih]
  refine ⟨fun x => L (c ^ (x.val : ℤ) * δ * c ^ (-(x.val : ℤ))), fun j => ?_⟩
  have hj : j = j % p + j / p * p := by
    rw [mul_comm]
    exact (Int.emod_add_mul_ediv j p).symm
  change L (c ^ ((j : ZMod p).val : ℤ) * δ * c ^ (-((j : ZMod p).val : ℤ))) = _
  rw [ZMod.val_intCast]
  conv_rhs => rw [hj]
  exact (per (j % p) (j / p)).symm

/-- Elements `m c ^ i`, `m' c ^ i'` (`m, m' ∈ M`, `0 ≤ i, i' < p`) lie in the same left coset of
`H` iff `i = i'` and `L (c ^ (-i) m c ^ i) = L (c ^ (-i) m' c ^ i)`. -/
theorem coset_criterion {p : ℕ} [Fact p.Prime] (M H : Subgroup G) [M.Normal] (hidx : M.index = p)
    (hHM : H ≤ M) {c : G} (hc : c ∉ M) (L : G → ZMod p)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) (hker : ∀ x ∈ M, L x = 0 ↔ x ∈ H)
    {m m' : G} (hm : m ∈ M) (hm' : m' ∈ M) {i i' : ℕ} (hi : i < p) (hi' : i' < p) :
    (m * c ^ i)⁻¹ * (m' * c ^ i') ∈ H ↔
      i = i' ∧ L (c ^ (-(i : ℤ)) * m * c ^ (i : ℤ)) = L (c ^ (-(i : ℤ)) * m' * c ^ (i : ℤ)) := by
  have hM : M.Normal := inferInstance
  have hinv : (c ^ (-(i : ℤ)))⁻¹ = c ^ (i : ℤ) := by rw [zpow_neg, inv_inv]
  have hconj : ∀ x ∈ M, c ^ (-(i : ℤ)) * x * c ^ (i : ℤ) ∈ M := fun x hx => by
    have h := hM.conj_mem x hx (c ^ (-(i : ℤ)))
    rwa [hinv] at h
  have hE : (m * c ^ i)⁻¹ * (m' * c ^ i') =
      c ^ (-(i : ℤ)) * (m⁻¹ * m') * c ^ (i : ℤ) * c ^ ((i' : ℤ) - i) := by
    rw [← zpow_natCast c i, ← zpow_natCast c i']
    group
  have hu : c ^ (-(i : ℤ)) * (m⁻¹ * m') * c ^ (i : ℤ) ∈ M := hconj _ (mul_mem (inv_mem hm) hm')
  have hL : L (c ^ (-(i : ℤ)) * (m⁻¹ * m') * c ^ (i : ℤ)) =
      -L (c ^ (-(i : ℤ)) * m * c ^ (i : ℤ)) + L (c ^ (-(i : ℤ)) * m' * c ^ (i : ℤ)) := by
    have e : c ^ (-(i : ℤ)) * (m⁻¹ * m') * c ^ (i : ℤ) =
        (c ^ (-(i : ℤ)) * m * c ^ (i : ℤ))⁻¹ * (c ^ (-(i : ℤ)) * m' * c ^ (i : ℤ)) := by group
    rw [e, hadd _ (inv_mem (hconj m hm)) _ (hconj m' hm'), sl_map_inv M L hadd (hconj m hm)]
  rw [hE]
  constructor
  · intro h
    have hcM : c ^ ((i' : ℤ) - i) ∈ M := (M.mul_mem_cancel_left hu).mp (hHM h)
    have hdvd := sl_dvd_of_zpow_mem M hidx hc hcM
    have hii : i = i' := by
      have hmod : i ≡ i' [MOD p] := (Nat.modEq_iff_dvd).mpr hdvd
      have h1 := hmod
      unfold Nat.ModEq at h1
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h1
    subst hii
    refine ⟨rfl, ?_⟩
    rw [sub_self, zpow_zero, mul_one] at h
    have h0 := (hker _ hu).mpr h
    rw [hL] at h0
    exact (neg_add_eq_zero.mp h0)
  · rintro ⟨rfl, hLeq⟩
    rw [sub_self, zpow_zero, mul_one]
    refine (hker _ hu).mp ?_
    rw [hL, hLeq, neg_add_cancel]

/-- **Trace formula** (paper, Lemma 4.2): the product of a signed word is `m c ^ i` with
`i = Φ mod p`, `m ∈ M`, and `L (c ^ (-i) m c ^ i)` is the second component of the label. -/
theorem signedProd_decomp {p : ℕ} [Fact p.Prime] (M : Subgroup G) [M.Normal]
    (hidx : M.index = p) {c δ : G} (hδ : δ ∈ M) (L : G → ZMod p)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) (f : ZMod p → ZMod p)
    (hf : ∀ j : ℤ, f (j : ZMod p) = L (c ^ j * δ * c ^ (-j))) (ws : List (ℤˣ × ℤˣ)) :
    ∃ m ∈ M, ∃ i : ℕ, i < p ∧ ((i : ℤ) : ZMod p) = (totalPhase ws : ZMod p) ∧
      signedProd δ c ws = m * c ^ i ∧
      L (c ^ (-(i : ℤ)) * m * c ^ (i : ℤ)) = (sweepLabel p f (L (c ^ p)) ws).2 := by
  have hp : p.Prime := Fact.out
  have hM : M.Normal := inferInstance
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hw : c ^ p ∈ M := sl_pow_prime_mem M hidx c
  -- the conjugates of `δ ^ ε` and their product
  let ts : List G := (ws.zip (phases ws)).map fun wφ =>
    c ^ wφ.2 * δ ^ ((wφ.1.1 : ℤˣ) : ℤ) * c ^ (-wφ.2)
  have hts : ∀ y ∈ ts, y ∈ M := by
    intro y hy
    obtain ⟨wφ, -, rfl⟩ := List.mem_map.mp hy
    have h := hM.conj_mem _ (zpow_mem hδ ((wφ.1.1 : ℤˣ) : ℤ)) (c ^ wφ.2)
    rwa [← zpow_neg] at h
  have hprod : signedProd δ c ws = ts.prod * c ^ totalPhase ws := signedProd_eq δ c ws
  -- `Φ = i + p ω`
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = totalPhase ws % p :=
    ⟨(totalPhase ws % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)⟩
  have hip : i < p := by
    have h := Int.emod_lt_of_pos (totalPhase ws) (by exact_mod_cast hp.pos : (0 : ℤ) < p)
    rw [← hi] at h
    exact_mod_cast h
  have hΦ : totalPhase ws = p * (totalPhase ws / p) + i := by
    rw [hi]
    exact (Int.mul_ediv_add_emod _ _).symm
  have hcast : ((i : ℤ) : ZMod p) = (totalPhase ws : ZMod p) := by
    rw [hi, ZMod.intCast_mod]
  have hcΦ : c ^ totalPhase ws = (c ^ p) ^ (totalPhase ws / p) * c ^ i := by
    conv_lhs => rw [hΦ]
    rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
  have hinv : (c ^ (-(i : ℤ)))⁻¹ = c ^ (i : ℤ) := by rw [zpow_neg, inv_inv]
  refine ⟨ts.prod * (c ^ p) ^ (totalPhase ws / p),
    mul_mem (list_prod_mem hts) (zpow_mem hw _), i, hip, hcast, ?_, ?_⟩
  · rw [hprod, hcΦ, mul_assoc]
  · have hcomm : (c ^ p) ^ (totalPhase ws / p) * c ^ (i : ℤ) =
        c ^ (i : ℤ) * (c ^ p) ^ (totalPhase ws / p) := by
      rw [← zpow_natCast c p, ← zpow_mul, zpow_mul_comm]
    have h1 : c ^ (-(i : ℤ)) * (ts.prod * (c ^ p) ^ (totalPhase ws / p)) * c ^ (i : ℤ) =
        c ^ (-(i : ℤ)) * ts.prod * (c ^ (-(i : ℤ)))⁻¹ * (c ^ p) ^ (totalPhase ws / p) := by
      rw [hinv, mul_assoc, mul_assoc, hcomm]
      simp only [mul_assoc]
    have hterm : ∀ wφ : (ℤˣ × ℤˣ) × ℤ,
        L (c ^ (-(i : ℤ)) * (c ^ wφ.2 * δ ^ ((wφ.1.1 : ℤˣ) : ℤ) * c ^ (-wφ.2)) *
          (c ^ (-(i : ℤ)))⁻¹) =
        ((wφ.1.1 : ℤˣ) : ℤ) • f ((wφ.2 - totalPhase ws : ℤ) : ZMod p) := by
      rintro ⟨⟨ε, η⟩, φ⟩
      have e : c ^ (-(i : ℤ)) * (c ^ φ * δ ^ ((ε : ℤˣ) : ℤ) * c ^ (-φ)) * (c ^ (-(i : ℤ)))⁻¹ =
          (c ^ (φ - i) * δ * c ^ (-(φ - i))) ^ ((ε : ℤˣ) : ℤ) := by
        rcases Int.units_eq_one_or ε with rfl | rfl
        · simp only [Units.val_one, zpow_one]
          group
        · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
          group
      have hmem : c ^ (φ - i) * δ * c ^ (-(φ - i)) ∈ M := by
        have h := hM.conj_mem _ hδ (c ^ (φ - i))
        rwa [← zpow_neg] at h
      have hc2 : ((φ - totalPhase ws : ℤ) : ZMod p) = ((φ - i : ℤ) : ZMod p) := by
        push_cast
        rw [← hcast]
        push_cast
        rfl
      change L (c ^ (-(i : ℤ)) * (c ^ φ * δ ^ ((ε : ℤˣ) : ℤ) * c ^ (-φ)) * (c ^ (-(i : ℤ)))⁻¹) =
        ((ε : ℤˣ) : ℤ) • f ((φ - totalPhase ws : ℤ) : ZMod p)
      rw [e, sl_map_zpow M L hadd hmem, hc2, hf]
    have hX := sl_map_conj_prod M L hadd (c ^ (-(i : ℤ))) ts hts
    change _ = ((ws.zip (phases ws)).map fun wφ =>
      ((wφ.1.1 : ℤˣ) : ℤ) • f ((wφ.2 - totalPhase ws : ℤ) : ZMod p)).sum +
      ((totalPhase ws / (p : ℤ) : ℤ) : ZMod p) * L (c ^ p)
    rw [h1, hadd _ (hM.conj_mem _ (list_prod_mem hts) _) _ (zpow_mem hw _), hX,
      sl_map_zpow M L hadd hw, zsmul_eq_mul, List.map_map]
    congr 2
    exact List.map_congr_left fun wφ _ => hterm wφ

/-- **Label criterion.** Two signed words lead to the same left coset of `H` iff they have the
same label. -/
theorem signedProd_mem_iff {p : ℕ} [Fact p.Prime] (M H : Subgroup G) [M.Normal]
    (hidx : M.index = p) (hHM : H ≤ M) {c δ : G} (hc : c ∉ M) (hδ : δ ∈ M) (L : G → ZMod p)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, L (x * y) = L x + L y) (hker : ∀ x ∈ M, L x = 0 ↔ x ∈ H)
    (f : ZMod p → ZMod p) (hf : ∀ j : ℤ, f (j : ZMod p) = L (c ^ j * δ * c ^ (-j)))
    (ws ws' : List (ℤˣ × ℤˣ)) :
    (signedProd δ c ws)⁻¹ * signedProd δ c ws' ∈ H ↔
      sweepLabel p f (L (c ^ p)) ws = sweepLabel p f (L (c ^ p)) ws' := by
  obtain ⟨m, hm, i, hi, hiΦ, hprod, hval⟩ := signedProd_decomp M hidx hδ L hadd f hf ws
  obtain ⟨m', hm', i', hi', hiΦ', hprod', hval'⟩ := signedProd_decomp M hidx hδ L hadd f hf ws'
  rw [hprod, hprod', coset_criterion M H hidx hHM hc L hadd hker hm hm' hi hi', Prod.ext_iff]
  have hfst : i = i' ↔ (sweepLabel p f (L (c ^ p)) ws).1 = (sweepLabel p f (L (c ^ p)) ws').1 := by
    change i = i' ↔ (totalPhase ws : ZMod p) = (totalPhase ws' : ZMod p)
    rw [← hiΦ, ← hiΦ']
    constructor
    · rintro rfl
      rfl
    · intro h
      have h' : ((i : ℕ) : ZMod p) = ((i' : ℕ) : ZMod p) := by exact_mod_cast h
      have := (ZMod.natCast_eq_natCast_iff' i i' p).mp h'
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at this
  constructor
  · rintro ⟨hii, hL⟩
    refine ⟨hfst.mp hii, ?_⟩
    rw [← hval, ← hval', ← hii]
    exact hL
  · rintro ⟨h1, h2⟩
    have hii := hfst.mpr h1
    refine ⟨hii, ?_⟩
    rw [hval, h2, ← hval', ← hii]

end FairTraversal
