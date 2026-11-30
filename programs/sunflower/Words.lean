import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.FinCases

/-!
# Lower bounds for the word-space constant `D`

At `r = 3`, a cap of nine words in `Fin 3 → Fin 3` has no three distinct words
that, in every coordinate, are all equal or pairwise distinct. At `r = 4`,
twenty-eight words in `Fin 3 → Fin 4` have no four such words.
-/

namespace SunflowerWords

/-- The sunflower-free condition of the Left to Solve word-space step `R1.H2`. -/
def WordFree (r n m : ℕ) (W : Finset (Fin n → Fin m)) : Prop :=
  ∀ w : Fin r → Fin n → Fin m,
    (∀ i, w i ∈ W) →
    (∀ j : Fin n, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
    ∀ a b, w a = w b

def appendEmbedding (a b m : ℕ) :
    ((Fin a → Fin m) × (Fin b → Fin m)) ↪ (Fin (a + b) → Fin m) :=
  ⟨fun p => Fin.append p.1 p.2, by
    intro p q h
    apply Prod.ext
    · funext j
      simpa using congrFun h (Fin.castAdd b j)
    · funext j
      simpa using congrFun h (Fin.natAdd a j)⟩

def wordProduct {a b m : ℕ} (U : Finset (Fin a → Fin m)) (V : Finset (Fin b → Fin m)) :
    Finset (Fin (a + b) → Fin m) :=
  (U ×ˢ V).map (appendEmbedding a b m)

@[simp]
theorem wordProduct_card {a b m : ℕ}
    (U : Finset (Fin a → Fin m)) (V : Finset (Fin b → Fin m)) :
    (wordProduct U V).card = U.card * V.card := by
  rw [wordProduct, Finset.card_map, Finset.card_product]

/-- Each coordinate block of a sunflower in a concatenated family still satisfies the
coordinate condition, even if the block words are not distinct. -/
theorem wordProduct_free {r a b m : ℕ}
    {U : Finset (Fin a → Fin m)} {V : Finset (Fin b → Fin m)}
    (hU : WordFree r a m U) (hV : WordFree r b m V) :
    WordFree r (a + b) m (wordProduct U V) := by
  intro w hw hcol
  have hpre (i : Fin r) : ∃ p ∈ U ×ˢ V, appendEmbedding a b m p = w i :=
    Finset.mem_map.mp (hw i)
  choose p hp hread using hpre
  have hleft (i : Fin r) (j : Fin a) : w i (Fin.castAdd b j) = (p i).1 j := by
    rw [← hread i]
    exact Fin.append_left _ _ _
  have hright (i : Fin r) (j : Fin b) : w i (Fin.natAdd a j) = (p i).2 j := by
    rw [← hread i]
    exact Fin.append_right _ _ _
  have h1 := hU (fun i => (p i).1) (fun i => (Finset.mem_product.mp (hp i)).1)
    (fun j => by simpa only [hleft] using hcol (Fin.castAdd b j))
  have h2 := hV (fun i => (p i).2) (fun i => (Finset.mem_product.mp (hp i)).2)
    (fun j => by simpa only [hright] using hcol (Fin.natAdd a j))
  intro i k
  rw [← hread i, ← hread k, Prod.ext (h1 i k) (h2 i k)]

#print axioms wordProduct_card
#print axioms wordProduct_free

def toWord (t : Fin 3 × Fin 3 × Fin 3) : Fin 3 → Fin 3 := ![t.1, t.2.1, t.2.2]

theorem toWord_injective : Function.Injective toWord := by
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [toWord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- A maximum cap in `AG(3,3)`, as coordinate triples. -/
def capTriples : Finset (Fin 3 × Fin 3 × Fin 3) :=
  {(0, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 2, 0),
   (2, 1, 1), (2, 1, 2), (2, 2, 1), (2, 2, 2)}

def cap : Finset (Fin 3 → Fin 3) := capTriples.map ⟨toWord, toWord_injective⟩

def Line (x y z : Fin 3 → Fin 3) : Prop :=
  ∀ j, (x j = y j ∧ y j = z j) ∨ (x j ≠ y j ∧ x j ≠ z j ∧ y j ≠ z j)

instance (x y z : Fin 3 → Fin 3) : Decidable (Line x y z) := by
  unfold Line
  infer_instance

theorem cap_card : cap.card = 9 := by
  rw [cap, Finset.card_map]
  decide

theorem capTriples_noLine : ∀ s ∈ capTriples, ∀ t ∈ capTriples, ∀ u ∈ capTriples,
    Line (toWord s) (toWord t) (toWord u) → s = t ∧ t = u := by
  decide

theorem cap_wordFree : WordFree 3 3 3 cap := by
  intro w hw hcol
  have hpre : ∀ i, ∃ s ∈ capTriples, toWord s = w i := fun i => by
    simpa [cap] using hw i
  choose s hs hsw using hpre
  have hline : Line (toWord (s 0)) (toWord (s 1)) (toWord (s 2)) := by
    simp only [hsw]
    intro j
    rcases hcol j with h | h
    · exact Or.inl ⟨h 0 1, h 1 2⟩
    · refine Or.inr ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · exact absurd (h e) (by decide)
      · exact absurd (h e) (by decide)
      · exact absurd (h e) (by decide)
  obtain ⟨h01, h12⟩ := capTriples_noLine _ (hs 0) _ (hs 1) _ (hs 2) hline
  have hall : ∀ i, w i = w 0 := by
    intro i
    rw [← hsw i, ← hsw 0]
    fin_cases i
    · rfl
    · exact congrArg toWord h01.symm
    · exact congrArg toWord (h01.trans h12).symm
  intro a b
  rw [hall a, hall b]

/-- No constant `D ≤ 2` satisfies the word-space bound of `R1.H2` at `r = 3`. -/
theorem three_le_of_bound (D : ℕ)
    (hD : ∀ (n m : ℕ) (W : Finset (Fin n → Fin m)), WordFree 3 n m W → W.card ≤ D ^ n) :
    3 ≤ D := by
  have h := hD 3 3 cap cap_wordFree
  rw [cap_card] at h
  by_contra hlt
  have : D ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

/-! ### Four petals: `D ≥ 4` -/

def toWord4 (t : Fin 4 × Fin 4 × Fin 4) : Fin 3 → Fin 4 := ![t.1, t.2.1, t.2.2]

theorem toWord4_injective : Function.Injective toWord4 := by
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [toWord4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Twenty-eight words of length three with no four-petal sunflower. -/
def quadTriples : Finset (Fin 4 × Fin 4 × Fin 4) :=
  {(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0),
   (0, 2, 1), (0, 2, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1),
   (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2),
   (2, 1, 0), (2, 1, 1), (2, 1, 3), (2, 2, 2), (2, 3, 2), (3, 2, 0), (3, 2, 1)}

def quad : Finset (Fin 3 → Fin 4) := quadTriples.map ⟨toWord4, toWord4_injective⟩

def Line3 (x y z : Fin 3 → Fin 4) : Prop :=
  ∀ j, (x j = y j ∧ y j = z j) ∨ (x j ≠ y j ∧ x j ≠ z j ∧ y j ≠ z j)

def Line4 (x y z u : Fin 3 → Fin 4) : Prop :=
  ∀ j, (x j = y j ∧ y j = z j ∧ z j = u j) ∨
    (x j ≠ y j ∧ x j ≠ z j ∧ x j ≠ u j ∧ y j ≠ z j ∧ y j ≠ u j ∧ z j ≠ u j)

instance (x y z : Fin 3 → Fin 4) : Decidable (Line3 x y z) := by
  unfold Line3
  infer_instance

instance (x y z u : Fin 3 → Fin 4) : Decidable (Line4 x y z u) := by
  unfold Line4
  infer_instance

def twelveTriples : Finset (Fin 4 × Fin 4 × Fin 4) :=
  {(0, 0, 0), (0, 2, 3), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 3, 3),
   (2, 0, 0), (2, 2, 3), (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 3, 0)}

def twelveWords : Finset (Fin 3 → Fin 4) :=
  twelveTriples.map ⟨toWord4, toWord4_injective⟩

theorem twelveWords_card : twelveWords.card = 12 := by
  rw [twelveWords, Finset.card_map]
  decide

set_option maxRecDepth 4096 in
private theorem twelveTriples_noLine :
    ∀ s ∈ twelveTriples, ∀ t ∈ twelveTriples, ∀ u ∈ twelveTriples,
      Line3 (toWord4 s) (toWord4 t) (toWord4 u) → s = t := by
  decide +kernel

theorem twelveWords_free : WordFree 3 3 4 twelveWords := by
  intro w hw hcol
  have hpre : ∀ i, ∃ s ∈ twelveTriples, toWord4 s = w i := fun i => by
    simpa [twelveWords] using hw i
  choose s hs hsw using hpre
  have hline : Line3 (toWord4 (s 0)) (toWord4 (s 1)) (toWord4 (s 2)) := by
    simp only [hsw]
    intro j
    rcases hcol j with h | h
    · exact Or.inl ⟨h 0 1, h 1 2⟩
    · exact Or.inr ⟨fun e => absurd (h e) (by decide),
        fun e => absurd (h e) (by decide), fun e => absurd (h e) (by decide)⟩
  have h01 : w 0 = w 1 := by
    rw [← hsw 0, ← hsw 1, twelveTriples_noLine _ (hs 0) _ (hs 1) _ (hs 2) hline]
  intro a b
  funext j
  rcases hcol j with equal | distinct
  · exact equal a b
  · exact absurd (distinct (congrFun h01 j)) (by decide)

#print axioms twelveWords_card
#print axioms twelveWords_free

theorem quad_card : quad.card = 28 := by
  rw [quad, Finset.card_map]
  decide

/-- Every four-petal line restricts to a three-petal line, so the check runs over triples. -/
theorem quadTriples_noLine : ∀ s ∈ quadTriples, ∀ t ∈ quadTriples, s ≠ t →
    ∀ u ∈ quadTriples, Line3 (toWord4 s) (toWord4 t) (toWord4 u) →
    ∀ v ∈ quadTriples, ¬ Line4 (toWord4 s) (toWord4 t) (toWord4 u) (toWord4 v) := by
  decide +kernel

theorem quad_wordFree : WordFree 4 3 4 quad := by
  intro w hw hcol
  have hpre : ∀ i, ∃ s ∈ quadTriples, toWord4 s = w i := fun i => by
    simpa [quad] using hw i
  choose s hs hsw using hpre
  have hline : Line4 (w 0) (w 1) (w 2) (w 3) := by
    intro j
    rcases hcol j with h | h
    · exact Or.inl ⟨h 0 1, h 1 2, h 2 3⟩
    · refine Or.inr ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_,
        fun e => ?_⟩ <;> exact absurd (h e) (by decide)
  have h01 : w 0 = w 1 := by
    by_contra hne
    have hst : s 0 ≠ s 1 := fun e => hne (by rw [← hsw 0, ← hsw 1, e])
    have h3 : Line3 (w 0) (w 1) (w 2) := fun j => by
      rcases hline j with h | h
      · exact Or.inl ⟨h.1, h.2.1⟩
      · exact Or.inr ⟨h.1, h.2.1, h.2.2.2.1⟩
    rw [← hsw 0, ← hsw 1, ← hsw 2] at h3
    rw [← hsw 0, ← hsw 1, ← hsw 2, ← hsw 3] at hline
    exact quadTriples_noLine _ (hs 0) _ (hs 1) hst _ (hs 2) h3 _ (hs 3) hline
  have hall : ∀ i, w i = w 0 := by
    intro i
    funext j
    rcases hcol j with h | h
    · exact h i 0
    · exact absurd (congrFun h01 j) (fun e => absurd (h e) (by decide))
  intro a b
  rw [hall a, hall b]

/-- No constant `D ≤ 3` satisfies the word-space bound of `R1.H2` at `r = 4`. -/
theorem four_le_of_bound (D : ℕ)
    (hD : ∀ (n m : ℕ) (W : Finset (Fin n → Fin m)), WordFree 4 n m W → W.card ≤ D ^ n) :
    4 ≤ D := by
  have h := hD 3 4 quad quad_wordFree
  rw [quad_card] at h
  by_contra hlt
  have : D ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

#print axioms three_le_of_bound
#print axioms four_le_of_bound

/-! ### All petal counts: `D ≥ r` -/

private abbrev Triple := ℕ × ℕ × ℕ

private def s4Base (k : ℕ) : Finset Triple :=
  Finset.range (k - 1) ×ˢ (Finset.range k ×ˢ Finset.range k)

private def s4Fresh (k : ℕ) : Finset Triple :=
  (Finset.range (k - 1) ×ˢ Finset.range k).image
    (fun (p, j) => (k - 1, p + 1, k + p * k + j))

private def s4Row (k p : ℕ) : ℕ :=
  if p = 0 then 0 else k + p - 1

private def s4Cross (k : ℕ) : Finset Triple :=
  (Finset.range k).image (fun p => (k - 1, s4Row k p, k - 1))

private def s4Last (k : ℕ) : Finset Triple :=
  (Finset.range (k - 1)).image (fun j => (k, 0, j))

private def s4 (k : ℕ) : Finset Triple :=
  s4Base k ∪ s4Fresh k ∪ s4Cross k ∪ s4Last k

private theorem s4Row_eq_zero_or_ge {k p : ℕ} : s4Row k p = 0 ∨ k ≤ s4Row k p := by
  unfold s4Row
  split <;> omega

private theorem s4_cases {k a b c : ℕ} (h : (a, b, c) ∈ s4 k) :
    (a < k - 1 ∧ b < k ∧ c < k) ∨
    (a = k - 1 ∧ ∃ p < k - 1, ∃ j < k, b = p + 1 ∧ c = k + p * k + j) ∨
    (a = k - 1 ∧ c = k - 1 ∧ ∃ p < k, b = s4Row k p) ∨
    (a = k ∧ b = 0 ∧ c < k - 1) := by
  simp only [s4, Finset.mem_union] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (by simpa [s4Base] using h)
  · simp only [s4Fresh, Finset.mem_image, Prod.exists, Finset.mem_product,
      Finset.mem_range, Prod.mk.injEq] at h
    obtain ⟨p, j, ⟨hp, hj⟩, ha, hb, hc⟩ := h
    exact Or.inr (Or.inl ⟨ha.symm, p, hp, j, hj, hb.symm, hc.symm⟩)
  · simp only [s4Cross, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h
    obtain ⟨p, hp, ha, hb, hc⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨ha.symm, hc.symm, p, hp, hb.symm⟩))
  · simp only [s4Last, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h
    obtain ⟨j, hj, ha, hb, hc⟩ := h
    exact Or.inr (Or.inr (Or.inr ⟨ha.symm, hb.symm, hc ▸ hj⟩))

private theorem s4_card (k : ℕ) (hk : 2 ≤ k) : (s4 k).card = k ^ 3 + k - 1 := by
  have hf : (s4Fresh k).card = (k - 1) * k := by
    rw [s4Fresh, Finset.card_image_of_injective, Finset.card_product]
    · simp
    · rintro ⟨p, j⟩ ⟨p', j'⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      have hp : p = p' := by omega
      subst p'
      omega
  have hx : (s4Cross k).card = k := by
    rw [s4Cross, Finset.card_image_of_injective, Finset.card_range]
    intro p p' h
    simp only [Prod.mk.injEq] at h
    simp only [s4Row] at h
    split at h <;> split at h <;> omega
  have hy : (s4Last k).card = k - 1 := by
    rw [s4Last, Finset.card_image_of_injective, Finset.card_range]
    intro j j' h
    exact congrArg (fun t : Triple => t.2.2) h
  have hd1 : Disjoint (s4Base k) (s4Fresh k) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c⟩ hb hf
    simp [s4Base] at hb
    simp only [s4Fresh, Finset.mem_image, Prod.exists, Prod.mk.injEq] at hf
    obtain ⟨p, j, _, ha, _, _⟩ := hf
    omega
  have hd2 : Disjoint (s4Base k ∪ s4Fresh k) (s4Cross k) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c⟩ h hx'
    simp only [s4Cross, Finset.mem_image, Prod.mk.injEq] at hx'
    obtain ⟨p, _, ha, _, hc⟩ := hx'
    rcases Finset.mem_union.mp h with h | h
    · simp [s4Base] at h
      omega
    · simp only [s4Fresh, Finset.mem_image, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨q, j, _, _, _, hc'⟩ := h
      omega
  have hd3 : Disjoint (s4Base k ∪ s4Fresh k ∪ s4Cross k) (s4Last k) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c⟩ h hy'
    simp only [s4Last, Finset.mem_image, Prod.mk.injEq] at hy'
    obtain ⟨j, _, ha, _, _⟩ := hy'
    simp only [Finset.mem_union] at h
    rcases h with (h | h) | h
    · simp [s4Base] at h
      omega
    · simp only [s4Fresh, Finset.mem_image, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨_, _, _, ha', _, _⟩ := h
      omega
    · simp only [s4Cross, Finset.mem_image, Prod.mk.injEq] at h
      obtain ⟨_, _, ha', _, _⟩ := h
      omega
  rw [s4, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, hf, hx, hy]
  simp only [s4Base, Finset.card_product, Finset.card_range]
  have he : k - 1 + 1 = k := by omega
  have hb : (k - 1) * k + k = k * k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, he]
  have hm : (k - 1) * (k * k) + k * k = k ^ 3 := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, he, pow_succ, pow_two, Nat.mul_assoc]
  omega

private theorem not_injective_below {k : ℕ} {f : Fin (k + 1) → ℕ} (hf : ∀ i, f i < k) :
    ¬ Function.Injective f := by
  intro h
  have hg : Function.Injective (fun i => (⟨f i, hf i⟩ : Fin k)) :=
    fun _ _ hij => h (congrArg Fin.val hij)
  have hcard := Fintype.card_le_of_injective _ hg
  simp at hcard

private theorem s4_noPattern {k : ℕ} (hk : 2 ≤ k)
    (a b c : Fin (k + 1) → ℕ) (hw : ∀ i, (a i, b i, c i) ∈ s4 k)
    (ha : (∀ i j, a i = a j) ∨ Function.Injective a)
    (hb : (∀ i j, b i = b j) ∨ Function.Injective b)
    (hc : (∀ i j, c i = c j) ∨ Function.Injective c) :
    (∀ i j, a i = a j) ∧ (∀ i j, b i = b j) ∧ (∀ i j, c i = c j) := by
  have hs := fun i => s4_cases (hw i)
  have hsX : ∀ i, a i = k - 1 →
      (∃ p < k - 1, ∃ j < k, b i = p + 1 ∧ c i = k + p * k + j) ∨
      (c i = k - 1 ∧ ∃ p < k, b i = s4Row k p) := by
    intro i h
    rcases hs i with hs' | hs' | hs' | hs'
    · omega
    · exact Or.inl hs'.2
    · exact Or.inr hs'.2
    · omega
  rcases ha with ha | ha
  · refine ⟨ha, ?_⟩
    by_cases h : a 0 < k - 1
    · have hbc : ∀ i, b i < k ∧ c i < k := by
        intro i
        have hai := ha i 0
        rcases hs i with hi | hi | hi | hi
        · exact hi.2
        · omega
        · omega
        · omega
      exact ⟨hb.resolve_right (not_injective_below fun i => (hbc i).1),
        hc.resolve_right (not_injective_below fun i => (hbc i).2)⟩
    · by_cases hm : a 0 = k - 1
      · have hx := fun i => hsX i ((ha i 0).trans hm)
        clear h hm
        rcases hb with hb | hb
        · refine ⟨hb, hc.resolve_right ?_⟩
          intro hci
          by_cases hlow : 0 < b 0 ∧ b 0 < k
          · have hf : ∀ i, ∃ j < k, c i = k + (b 0 - 1) * k + j := by
              intro i
              have hbi := hb i 0
              rcases hx i with ⟨p, hp, j, hj, hbp, hcj⟩ | ⟨_, p, _, hbp⟩
              · have hp' : p = b 0 - 1 := by omega
                exact ⟨j, hj, hp' ▸ hcj⟩
              · rcases s4Row_eq_zero_or_ge (k := k) (p := p) with hz | hk'
                · omega
                · omega
            choose j hj hfit using hf
            exact not_injective_below hj (fun i l hij => hci (by rw [hfit i, hfit l, hij]))
          · have heq : ∀ i, c i = k - 1 := by
              intro i
              have hbi := hb i 0
              rcases hx i with ⟨p, hp, j, hj, hbp, hcj⟩ | ⟨hci', _⟩
              · exact (hlow (by omega)).elim
              · exact hci'
            exact not_injective_below (f := fun _ => 0) (fun _ => by omega)
              (fun i l _ => hci ((heq i).trans (heq l).symm))
        · exfalso
          rcases hc with hc | hc
          · by_cases hz : c 0 = k - 1
            · have hf : ∀ i, ∃ p < k, b i = s4Row k p := by
                intro i
                have hci := hc i 0
                rcases hx i with ⟨p, hp, j, hj, hbp, hcj⟩ | ⟨_, hi⟩
                · omega
                · exact hi
              choose p hp hfit using hf
              exact not_injective_below hp (fun i l hij => hb (by rw [hfit i, hfit l, hij]))
            · have hf : ∀ i, b i < k := by
                intro i
                have hci := hc i 0
                rcases hx i with ⟨p, hp, j, hj, hbp, hcj⟩ | ⟨hci', _⟩ <;> omega
              exact not_injective_below hf hb
          · let slot (i : Fin (k + 1)) := if c i = k - 1 then 0 else b i
            have hslot : ∀ i, slot i < k := by
              intro i
              rcases hx i with ⟨p, hp, j, hj, hbp, hcj⟩ | ⟨hci, _⟩
              · simp only [slot, if_neg (show c i ≠ k - 1 by omega)]
                omega
              · simp [slot, hci, show 0 < k by omega]
            apply not_injective_below hslot
            intro i l hil
            change (if c i = k - 1 then 0 else b i) = (if c l = k - 1 then 0 else b l) at hil
            have hpos : ∀ t, c t ≠ k - 1 → 0 < b t := by
              intro t ht
              rcases hx t with ⟨p, hp, j, hj, hbp, hcj⟩ | ⟨hct, _⟩ <;> omega
            split at hil <;> split at hil
            · exact hc (by omega)
            · have := hpos l (by assumption)
              omega
            · have := hpos i (by assumption)
              omega
            · exact hb hil
      · have hbc : ∀ i, b i = 0 ∧ c i < k := by
          intro i
          have hai := ha i 0
          rcases hs i with hi | hi | hi | hi
          · omega
          · omega
          · omega
          · exact ⟨hi.2.1, by omega⟩
        exact ⟨fun i j => ((hbc i).1).trans (hbc j).1.symm,
          hc.resolve_right (not_injective_below fun i => (hbc i).2)⟩
  · exfalso
    have hsurj : Function.Surjective (fun i => (⟨a i, by
        rcases hs i with hi | hi | hi | hi <;> omega⟩ : Fin (k + 1))) :=
      Finite.surjective_of_injective (fun _ _ hij => ha (congrArg Fin.val hij))
    obtain ⟨x, hx⟩ := hsurj ⟨k - 1, by omega⟩
    obtain ⟨y, hy⟩ := hsurj ⟨k, by omega⟩
    have hax : a x = k - 1 := congrArg Fin.val hx
    have hay : a y = k := congrArg Fin.val hy
    have hy' : b y = 0 ∧ c y < k - 1 := by
      rcases hs y with hi | hi | hi | hi
      · omega
      · omega
      · omega
      · exact hi.2
    rcases hsX x hax with ⟨p, hp, j, hj, hbp, hcj⟩ | ⟨hcx, _⟩
    · have hbi : Function.Injective b := hb.resolve_left (fun h => by
        have := h x y
        omega)
      apply not_injective_below (f := b) _ hbi
      intro i
      by_cases hi : i = x
      · subst i
        omega
      · have hne : a i ≠ a x := fun e => hi (ha e)
        rcases hs i with h | h | h | h <;> omega
    · have hci : Function.Injective c := hc.resolve_left (fun h => by
        have := h x y
        omega)
      apply not_injective_below (f := c) _ hci
      intro i
      by_cases hi : i = x
      · subst i
        omega
      · have hne : a i ≠ a x := fun e => hi (ha e)
        rcases hs i with h | h | h | h <;> omega

/-- The S4 construction beats the full `(r - 1)`-letter cube for every `r ≥ 3`. -/
theorem exists_s4_wordFree (r : ℕ) (hr : 3 ≤ r) :
    ∃ (m : ℕ) (W : Finset (Fin 3 → Fin m)), WordFree r 3 m W ∧
      W.card = (r - 1) ^ 3 + (r - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : 2 ≤ k := by omega
  let m := k * k + 2 * k + 1
  have hbounds : ∀ t : {t // t ∈ s4 k}, t.val.1 < m ∧ t.val.2.1 < m ∧ t.val.2.2 < m := by
    rintro ⟨⟨a, b, c⟩, ht⟩
    rcases s4_cases ht with h | h | h | h
    · dsimp [m]
      omega
    · obtain ⟨ha, p, hp, j, hj, hb, hc⟩ := h
      have hm := Nat.mul_le_mul_right k (show p ≤ k by omega)
      dsimp [m]
      omega
    · obtain ⟨ha, hc, p, hp, hb⟩ := h
      dsimp [m]
      unfold s4Row at hb
      split at hb <;> omega
    · dsimp [m]
      omega
  let e : {t // t ∈ s4 k} ↪ (Fin 3 → Fin m) :=
    ⟨fun t => ![⟨t.val.1, (hbounds t).1⟩, ⟨t.val.2.1, (hbounds t).2.1⟩,
      ⟨t.val.2.2, (hbounds t).2.2⟩], by
      intro x y h
      apply Subtype.ext
      exact Prod.ext (congrArg Fin.val (congrFun h 0))
        (Prod.ext (congrArg Fin.val (congrFun h 1)) (congrArg Fin.val (congrFun h 2)))⟩
  refine ⟨m, (s4 k).attach.map e, ?_, ?_⟩
  · intro w hw hcol
    have hmem : ∀ i, ((w i 0).val, (w i 1).val, (w i 2).val) ∈ s4 k := by
      intro i
      obtain ⟨t, _, he⟩ := Finset.mem_map.mp (hw i)
      rw [← he]
      exact t.property
    have hval (j : Fin 3) :
        (∀ i l, (w i j).val = (w l j).val) ∨ Function.Injective (fun i => (w i j).val) := by
      rcases hcol j with h | h
      · exact Or.inl fun i l => congrArg Fin.val (h i l)
      · exact Or.inr fun _ _ h' => h (Fin.ext h')
    obtain ⟨ha, hb, hc⟩ := s4_noPattern hk _ _ _ hmem (hval 0) (hval 1) (hval 2)
    intro i l
    funext j
    fin_cases j
    · exact Fin.ext (ha i l)
    · exact Fin.ext (hb i l)
    · exact Fin.ext (hc i l)
  · rw [Finset.card_map, Finset.card_attach, s4_card k hk]
    rw [show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega]
    omega

/-- Every integer bound in the word-space step is at least the petal count. -/
theorem petals_le_of_bound (r D : ℕ) (hr : 3 ≤ r)
    (hD : ∀ (n m : ℕ) (W : Finset (Fin n → Fin m)), WordFree r n m W → W.card ≤ D ^ n) :
    r ≤ D := by
  obtain ⟨m, W, hW, hcard⟩ := exists_s4_wordFree r hr
  by_contra hlt
  have hpow : D ^ 3 ≤ (r - 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h := hD 3 m W hW
  rw [hcard] at h
  omega

#print axioms exists_s4_wordFree
#print axioms petals_le_of_bound


end SunflowerWords
