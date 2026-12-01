import Mathlib

/-!
# Fair traversal for prime-fourth groups of nilpotency class at most two

This file formalizes the algebraic and combinatorial cores of the G19
theorem:
1. `deletion_lift_mix`: mixing `k` near-uniform profiles (one per color
   deletion or coset lift) with weights `(β i - α i)⁻¹`.
2. Index-bound inequalities confirming `α < β` for indices `p`, `p²`, `p³`
   at order `p⁴`, plus the exact order-81 obstruction weights.
3. `three_sector_mix`: convex combination of any three profiles that each
   exceed the target `t` in their own coordinate and stay below `t` in the
   other two.
4. `parabAt_bijective` and `parabModP2_bijective`: the parabolic coset-lifting
   bijections on `ZMod p × ZMod p` (with arbitrary shift `r`) and
   `ZMod (p * p) × ZMod p` for all odd primes `p`.
-/

namespace Gillibert.PrimeFourthClassTwo

section Mixing

theorem deletion_lift_mix {k : ℕ} (hk : 2 ≤ k) {N : ℚ}
    (α β : Fin k → ℚ)
    (hsum : ∀ i, α i + ((k : ℚ) - 1) * β i = N)
    (hlt : ∀ i, α i < β i) :
    ∃ w : Fin k → ℚ, (∀ i, 0 < w i) ∧
      ∀ j : Fin k,
        (∑ i : Fin k, w i * (if i = j then α i else β i)) =
          (∑ i : Fin k, w i) * (N / (k : ℚ)) := by
  let w : Fin k → ℚ := fun i => (β i - α i)⁻¹
  have hw : ∀ i, 0 < w i := fun i => inv_pos.mpr (sub_pos.mpr (hlt i))
  have hcoord : ∀ j : Fin k,
      (∑ i : Fin k, w i * (if i = j then α i else β i)) =
        (∑ i : Fin k, w i * β i) - 1 := by
    intro j
    have hsplit : ∀ i : Fin k,
        w i * (if i = j then α i else β i) =
          w i * β i - (if i = j then w i * (β i - α i) else 0) := by
      intro i
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h1 : w j * (β j - α j) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr (hlt j).ne')
    rw [h1]
  have htot : (k : ℚ) * ((∑ i : Fin k, w i * β i) - 1) = (∑ i : Fin k, w i) * N := by
    calc
      (k : ℚ) * ((∑ i : Fin k, w i * β i) - 1)
          = ∑ _j : Fin k, ((∑ i : Fin k, w i * β i) - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
      _ = ∑ j : Fin k, ∑ i : Fin k, w i * (if i = j then α i else β i) := by
            refine Finset.sum_congr rfl fun j _ => (hcoord j).symm
      _ = ∑ i : Fin k, ∑ j : Fin k, w i * (if i = j then α i else β i) :=
            Finset.sum_comm
      _ = ∑ i : Fin k, w i * (∑ j : Fin k, if i = j then α i else β i) := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      _ = ∑ i : Fin k, w i * N := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            have hinner :
                (∑ j : Fin k, if i = j then α i else β i) =
                  α i + ((k : ℚ) - 1) * β i := by
              have hrewrite : ∀ j : Fin k,
                  (if i = j then α i else β i) = β i + (if j = i then α i - β i else 0) := by
                intro j
                by_cases hji : j = i
                · subst hji; simp
                · have hij : i ≠ j := Ne.symm hji
                  simp [hij, hji]
              simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
              ring
            rw [hinner, hsum i]
      _ = (∑ i : Fin k, w i) * N := (Finset.sum_mul ..).symm
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  refine ⟨w, hw, fun j => ?_⟩
  rw [hcoord j]
  apply (mul_left_cancel₀ hk0)
  rw [htot]
  field_simp [hk0]

theorem order81_obstruction_weights :
    (9 : ℚ) * 0 + 9 * (80 / 3) + 9 * (80 / 3) + 10 * 26 = 37 * 20 ∧
    (9 : ℚ) * (80 / 3) + 9 * (80 / 3) + 9 * (80 / 3) + 10 * 2 = 37 * 20 := by
  norm_num

theorem index_p_lt_target {p k : ℚ} (hp : 3 ≤ p) (hk : k ≤ (p ^ 3 + 1) / 2) :
    k * (p - 1) < p ^ 4 - 1 := by
  have hp1 : 0 < p - 1 := by linarith
  have h1 : k * (p - 1) ≤ (p ^ 3 + 1) / 2 * (p - 1) :=
    mul_le_mul_of_nonneg_right hk hp1.le
  have h2 : 0 < (p ^ 4 - 1) - (p ^ 3 + 1) / 2 * (p - 1) := by
    have hfact : (p ^ 4 - 1) - (p ^ 3 + 1) / 2 * (p - 1) =
        (p - 1) * (p ^ 3 + 2 * p ^ 2 + 2 * p + 1) / 2 := by ring
    rw [hfact]
    positivity
  linarith

theorem index_p2_lt_target {p k : ℚ} (hp : 3 ≤ p) (hk : k ≤ (p ^ 2 + 1) / 2) :
    k * (p ^ 2 - 1) < p ^ 4 - 1 := by
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  have h1 : k * (p ^ 2 - 1) ≤ (p ^ 2 + 1) / 2 * (p ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right hk hp2.le
  have h2 : (p ^ 2 + 1) / 2 * (p ^ 2 - 1) = (p ^ 4 - 1) / 2 := by ring
  have h3 : 0 < p ^ 4 - 1 := by nlinarith [sq_nonneg p]
  linarith

theorem index_p3_lt_target {p k : ℚ} (hp : 3 ≤ p) (hk : k ≤ (p + 1) / 2) :
    k * (p ^ 3 - 1) < p ^ 4 - 1 := by
  have hp3 : 0 < p ^ 3 - 1 := by nlinarith [sq_nonneg p]
  have h1 : k * (p ^ 3 - 1) ≤ (p + 1) / 2 * (p ^ 3 - 1) :=
    mul_le_mul_of_nonneg_right hk hp3.le
  have h2 : 0 < (p ^ 4 - 1) - (p + 1) / 2 * (p ^ 3 - 1) := by
    have hfact : (p ^ 4 - 1) - (p + 1) / 2 * (p ^ 3 - 1) =
        (p - 1) * (p ^ 3 + 1) / 2 := by ring
    rw [hfact]
    have hp1 : 0 < p - 1 := by linarith
    positivity
  linarith

theorem three_sector_mix {t x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℚ}
    (hs₁ : x₁ + y₁ + z₁ = 3 * t) (hs₂ : x₂ + y₂ + z₂ = 3 * t)
    (hs₃ : x₃ + y₃ + z₃ = 3 * t)
    (hy₁ : y₁ < t) (hz₁ : z₁ < t)
    (hx₂ : x₂ < t) (hz₂ : z₂ < t)
    (hx₃ : x₃ < t) (hy₃ : y₃ < t) :
    ∃ w₁ w₂ w₃ : ℚ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧
      w₁ * x₁ + w₂ * x₂ + w₃ * x₃ = (w₁ + w₂ + w₃) * t ∧
      w₁ * y₁ + w₂ * y₂ + w₃ * y₃ = (w₁ + w₂ + w₃) * t ∧
      w₁ * z₁ + w₂ * z₂ + w₃ * z₃ = (w₁ + w₂ + w₃) * t := by
  set a₁ := t - y₁
  set b₁ := t - z₁
  set c₂ := t - x₂
  set d₂ := t - z₂
  set e₃ := t - x₃
  set f₃ := t - y₃
  have ha₁ : 0 < a₁ := sub_pos.mpr hy₁
  have hb₁ : 0 < b₁ := sub_pos.mpr hz₁
  have hc₂ : 0 < c₂ := sub_pos.mpr hx₂
  have hd₂ : 0 < d₂ := sub_pos.mpr hz₂
  have he₃ : 0 < e₃ := sub_pos.mpr hx₃
  have hf₃ : 0 < f₃ := sub_pos.mpr hy₃
  refine ⟨c₂ * e₃ + c₂ * f₃ + d₂ * e₃,
          a₁ * e₃ + a₁ * f₃ + b₁ * f₃,
          a₁ * d₂ + b₁ * c₂ + b₁ * d₂,
          by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · linear_combination (c₂ * e₃ + c₂ * f₃ + d₂ * e₃) * hs₁
  · linear_combination (a₁ * e₃ + a₁ * f₃ + b₁ * f₃) * hs₂
  · linear_combination (a₁ * d₂ + b₁ * c₂ + b₁ * d₂) * hs₃

theorem m_p3_lifted_bounds {p : ℚ} (hp : 3 ≤ p) :
    let t := (p ^ 4 - 1) / 3
    p * (p ^ 3 - p) + p * (p - 1) + (p - 1) = 3 * t ∧
    p * (p - 1) < t ∧ p - 1 < t ∧
    p * (p ^ 3 - p ^ 2) + p * (p ^ 2 - 1) + (p - 1) = 3 * t ∧
    p * (p ^ 2 - 1) < t := by
  dsimp
  have h1 : 3 * (p * (p ^ 2 - 1)) < p ^ 4 - 1 := by
    have hdiff : (p ^ 4 - 1) - 3 * (p * (p ^ 2 - 1)) =
        (p - 3) * p ^ 3 + (3 * p - 1) := by ring
    have hp3 : 0 ≤ (p - 3) * p ^ 3 := mul_nonneg (by linarith) (by positivity)
    linarith
  have h2 : p * (p - 1) ≤ p * (p ^ 2 - 1) := by
    nlinarith [sq_nonneg p]
  have h3 : p - 1 ≤ p * (p - 1) := by nlinarith
  exact ⟨by ring, by linarith, by linarith, by ring, by linarith⟩

theorem central_product_mix {p : ℚ} (hp : 3 ≤ p) :
    let t := (p ^ 4 - 1) / 3
    ∃ w₁ w₂ : ℚ, 0 < w₁ ∧ 0 < w₂ ∧
      w₁ * ((p ^ 4 - p) / 2) + w₂ * ((p ^ 2 - 1) / 2) = (w₁ + w₂) * t ∧
      w₁ * (p - 1) + w₂ * (p ^ 4 - p ^ 2) = (w₁ + w₂) * t := by
  dsimp
  refine ⟨2 * p ^ 4 - 3 * p ^ 2 + 1, p ^ 4 - 3 * p + 2, ?_, ?_, ?_, ?_⟩
  · have h : 2 * p ^ 4 - 3 * p ^ 2 + 1 = (p ^ 2 - 1) * (2 * p ^ 2 - 1) := by ring
    rw [h]
    exact mul_pos (by nlinarith) (by nlinarith)
  · have hp2 : 9 ≤ p ^ 2 := by nlinarith
    have hp4 : 81 ≤ p ^ 4 := by nlinarith
    nlinarith
  · ring
  · ring

theorem rank_two_class_two_mix {p : ℚ} (hp : 3 ≤ p) :
    let t := (p ^ 4 - 1) / 2
    ∃ w₁ w₂ : ℚ, 0 < w₁ ∧ 0 < w₂ ∧
      w₁ * (p ^ 4 - p ^ 2) + w₂ * (p ^ 3 - 1) = (w₁ + w₂) * t ∧
      w₁ * (p ^ 2 - 1) + w₂ * (p ^ 4 - p ^ 3) = (w₁ + w₂) * t := by
  dsimp
  refine ⟨p ^ 4 - 2 * p ^ 3 + 1, p ^ 4 - 2 * p ^ 2 + 1, ?_, ?_, ?_, ?_⟩
  · have h : p ^ 4 - 2 * p ^ 3 + 1 = p ^ 3 * (p - 2) + 1 := by ring
    have hp3 : 0 < p ^ 3 * (p - 2) := mul_pos (by positivity) (by linarith)
    linarith
  · have h : p ^ 4 - 2 * p ^ 2 + 1 = (p ^ 2 - 1) ^ 2 := by ring
    rw [h]
    exact pow_pos (by nlinarith) 2
  · ring
  · ring

end Mixing

section ParabolicModP

variable {p : ℕ}

private theorem fin_cast_injective : Function.Injective (fun i : Fin p => (i.val : ZMod p)) := by
  intro i j hij
  apply Fin.ext
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    using congrArg ZMod.val hij

/-- Coset coordinates `(y, w)` at round `i`, intra-cycle step `j` for shift `r`. -/
def parabAt (half r : ZMod p) (idx : Fin p × Fin p) : ZMod p × ZMod p :=
  let (i, j) := idx
  let y : ZMod p := (j.val : ZMod p) - 2 * (i.val : ZMod p)
  let w : ZMod p := (i.val : ZMod p) + (1 + r) * (y * (y - 1) * half) + y
  (y, w)

/-- One intra-cycle step `(ε = +1, d = +1)` in coset coordinates `(y, w)`
    with invariant `x = (1 + r) * y`. -/
def parabIntra (r : ZMod p) (st : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (st.1 + 1, st.2 + (1 + r) * st.1 + 1)

/-- One inter-cycle splice step `(ε = -1, d = -1)` in coset coordinates `(y, w)`
    with invariant `x = (1 + r) * y`. -/
def parabSplice (r : ZMod p) (st : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (st.1 - 1, st.2 + r + 1 - (1 + r) * st.1)

theorem parabAt_bijective [NeZero p] (half r : ZMod p) :
    Function.Bijective (parabAt half r) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp [ZMod.card]⟩
  rintro ⟨i, j⟩ ⟨i', j'⟩ heq
  have hy := congrArg Prod.fst heq
  have hw := congrArg Prod.snd heq
  simp only [parabAt] at hy hw
  rw [hy] at hw
  have hi : i = i' := fin_cast_injective (add_right_cancel (add_right_cancel hw))
  subst i'
  have hj : j = j' := fin_cast_injective (sub_left_injective hy)
  subst j'
  rfl

theorem parab_intra_step {half : ZMod p} (hh : 2 * half = 1) (r : ZMod p)
    (i j j' : Fin p) (hs : j'.val = j.val + 1) :
    parabIntra r (parabAt half r (i, j)) = parabAt half r (i, j') := by
  simp only [parabIntra, parabAt, hs, Nat.cast_add, Nat.cast_one, Prod.mk.injEq]
  refine ⟨by ring, ?_⟩
  set y : ZMod p := (j.val : ZMod p) - 2 * (i.val : ZMod p)
  have hy : (j.val : ZMod p) + 1 - 2 * (i.val : ZMod p) = y + 1 := by ring
  rw [hy]
  linear_combination -(1 + r) * y * hh

theorem parab_splice_step {half : ZMod p} (hh : 2 * half = 1) (r : ZMod p)
    (i i' j j' : Fin p)
    (hi : i'.val = i.val + 1) (hj : j.val + 1 = p) (hj' : j'.val = 0) :
    parabSplice r (parabAt half r (i, j)) = parabAt half r (i', j') := by
  have hwrap : (j.val : ZMod p) + 1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add, hj, ZMod.natCast_self]
  simp only [parabSplice, parabAt, hi, hj', Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    Prod.mk.injEq]
  set y : ZMod p := (j.val : ZMod p) - 2 * (i.val : ZMod p)
  have hy : (0 : ZMod p) - 2 * ((i.val : ZMod p) + 1) = y - 1 := by
    linear_combination -hwrap
  refine ⟨hy.symm, ?_⟩
  rw [hy]
  linear_combination (1 + r) * (y - 1) * hh

end ParabolicModP

section ParabolicModP2

variable {p : ℕ}

private theorem fin_cast_injective_p2 :
    Function.Injective (fun j : Fin (p * p) => (j.val : ZMod (p * p))) := by
  intro a b hab
  apply Fin.ext
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
    using congrArg ZMod.val hab

/-- Coset coordinates `(x ∈ ZMod (p²), inv ∈ ZMod p)` at round `i`, step `j`. -/
def parabModP2At (half : ZMod p) (idx : Fin p × Fin (p * p)) :
    ZMod (p * p) × ZMod p :=
  let (i, j) := idx
  let x : ZMod (p * p) := (j.val : ZMod (p * p)) - 2 * (i.val : ZMod (p * p))
  let y : ZMod p := (j.val : ZMod p) - 2 * (i.val : ZMod p)
  let inv : ZMod p := -(i.val : ZMod p) - y * (y + 1) * half
  (x, inv)

/-- Intra-cycle step `(ε = +1, d = +1)` on `ZMod (p²) × ZMod p` with `y = x mod p`. -/
def parabModP2Intra (y : ZMod p) (st : ZMod (p * p) × ZMod p) :
    ZMod (p * p) × ZMod p :=
  (st.1 + 1, st.2 - (y + 1))

/-- Inter-cycle splice step `(ε = -1, d = -1)` on `ZMod (p²) × ZMod p` with `y = x mod p`. -/
def parabModP2Splice (y : ZMod p) (st : ZMod (p * p) × ZMod p) :
    ZMod (p * p) × ZMod p :=
  (st.1 - 1, st.2 + (y - 1))

theorem parabModP2At_bijective [NeZero p] (half : ZMod p) :
    Function.Bijective (parabModP2At half) := by
  have : NeZero (p * p) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne p)⟩
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp [ZMod.card]; ring⟩
  rintro ⟨i, j⟩ ⟨i', j'⟩ heq
  have hx := congrArg Prod.fst heq
  have hinv := congrArg Prod.snd heq
  simp only [parabModP2At] at hx hinv
  have hy : (j.val : ZMod p) - 2 * (i.val : ZMod p) =
      (j'.val : ZMod p) - 2 * (i'.val : ZMod p) := by
    have hmap := congrArg (ZMod.castHom (dvd_mul_left p p) (ZMod p)) hx
    simpa [map_sub, map_mul, map_natCast, map_ofNat] using hmap
  rw [hy] at hinv
  have hi : i = i' := fin_cast_injective (neg_injective (sub_left_injective hinv))
  subst i'
  have hj : j = j' := fin_cast_injective_p2 (sub_left_injective hx)
  subst j'
  rfl

theorem parabModP2_intra_step {half : ZMod p} (hh : 2 * half = 1)
    (i : Fin p) (j j' : Fin (p * p)) (hs : j'.val = j.val + 1) :
    parabModP2Intra ((j.val : ZMod p) - 2 * (i.val : ZMod p))
      (parabModP2At half (i, j)) = parabModP2At half (i, j') := by
  simp only [parabModP2Intra, parabModP2At, hs, Nat.cast_add, Nat.cast_one, Prod.mk.injEq]
  refine ⟨by ring, ?_⟩
  set y : ZMod p := (j.val : ZMod p) - 2 * (i.val : ZMod p)
  have hy : (j.val : ZMod p) + 1 - 2 * (i.val : ZMod p) = y + 1 := by ring
  rw [hy]
  linear_combination (y + 1) * hh

theorem parabModP2_splice_step {half : ZMod p} (hh : 2 * half = 1)
    (i i' : Fin p) (j j' : Fin (p * p))
    (hi : i'.val = i.val + 1) (hj : j.val + 1 = p * p) (hj' : j'.val = 0) :
    parabModP2Splice ((j.val : ZMod p) - 2 * (i.val : ZMod p))
      (parabModP2At half (i, j)) = parabModP2At half (i', j') := by
  have hwrap2 : (j.val : ZMod (p * p)) + 1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add, hj, ZMod.natCast_self]
  have hwrap : (j.val : ZMod p) + 1 = 0 := by
    have hmap := congrArg (ZMod.castHom (dvd_mul_left p p) (ZMod p)) hwrap2
    simpa [map_add, map_natCast, map_one, map_zero] using hmap
  simp only [parabModP2Splice, parabModP2At, hi, hj', Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, Prod.mk.injEq]
  refine ⟨by linear_combination hwrap2, ?_⟩
  set y : ZMod p := (j.val : ZMod p) - 2 * (i.val : ZMod p)
  have hy : (0 : ZMod p) - 2 * ((i.val : ZMod p) + 1) = y - 1 := by
    linear_combination -hwrap
  rw [hy]
  linear_combination -y * hh

end ParabolicModP2

#print axioms deletion_lift_mix
#print axioms order81_obstruction_weights
#print axioms index_p_lt_target
#print axioms index_p2_lt_target
#print axioms index_p3_lt_target
#print axioms three_sector_mix
#print axioms m_p3_lifted_bounds
#print axioms central_product_mix
#print axioms rank_two_class_two_mix
#print axioms parabAt_bijective
#print axioms parab_intra_step
#print axioms parab_splice_step
#print axioms parabModP2At_bijective
#print axioms parabModP2_intra_step
#print axioms parabModP2_splice_step

end Gillibert.PrimeFourthClassTwo
