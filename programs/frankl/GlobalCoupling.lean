import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Global coupling and independent union entropy gaps for Frankl's conjecture (F3)

This file formalizes three structural results for Attack Line F3:

1. `shannonEntropy_le_log_card` and `global_gain_le_indep_gap`:
   Any global coupling's union entropy gain `H(ν) - H(ν₀)` is bounded above by the
   independent union entropy gap `log |F| - H(ν₀)`.
2. `chainFamily_entropy_gap_lt_log_two` and `chainFamily_normalized_gain_lt`:
   On the chain family `C_N` of size `N ≥ 1`, union multiplicities are `r(A_k) = 2k + 1`
   and `log N - H(ν₀) < log 2`, so `(H(ν) - H(ν₀)) / log N < log 2 / log N → 0`.
   This rules out any unconditional constant-fraction entropy gain inequality.
3. `powerset_doubleCenteredVar` and `powerset_jiang_boost`:
   On the Boolean cube `P(Fin n)` (which has max element frequency `1/2`), union
   multiplicities are `r(S) = 3^|S|` and the double-centered log-multiplicity variance is
   exactly `V = (n / 16) * (log 3)^2`. Thus Jiang's frequency correction
   `V / (16 * (log N)^2) = (log 3)^2 / (256 * n * (log 2)^2)` decays as `O(1 / n)` even
   at `p = 1/2`.
-/

namespace Frankl

section General

variable {α : Type*} [DecidableEq α]

/-- Number of ordered pairs `(A, B) ∈ F × F` with `A ∪ B = S`. -/
def unionMult (F : Finset (Finset α)) (S : Finset α) : ℕ :=
  ((F ×ˢ F).filter fun p => p.1 ∪ p.2 = S).card

/-- Independent union law `ν₀(S) = r(S) / |F|²`. -/
noncomputable def indepUnionLaw (F : Finset (Finset α)) (S : Finset α) : ℝ :=
  (unionMult F S : ℝ) / ((F.card : ℝ) ^ 2)

/-- Natural-logarithm Shannon entropy on a finite support `F`. -/
noncomputable def shannonEntropy {β : Type*} (F : Finset β) (ν : β → ℝ) : ℝ :=
  -∑ S ∈ F, ν S * Real.log (ν S)

/-- Log-multiplicity matrix `c_{AB} = log r(A ∪ B)`. -/
noncomputable def logMultMatrix (F : Finset (Finset α)) (A B : Finset α) : ℝ :=
  Real.log (unionMult F (A ∪ B) : ℝ)

/-- Row mean of `c_{AB}` over `B ∈ F`. -/
noncomputable def logMultRowMean (F : Finset (Finset α)) (A : Finset α) : ℝ :=
  (∑ B ∈ F, logMultMatrix F A B) / (F.card : ℝ)

/-- Grand mean of `c_{AB}` over `A, B ∈ F`. -/
noncomputable def logMultTotMean (F : Finset (Finset α)) : ℝ :=
  (∑ A ∈ F, logMultRowMean F A) / (F.card : ℝ)

/-- Double-centered log-multiplicity matrix `R_{AB} = c_{AB} - c̄_A - c̄_B + c̄`. -/
noncomputable def doubleCenteredEntry (F : Finset (Finset α)) (A B : Finset α) : ℝ :=
  logMultMatrix F A B - logMultRowMean F A - logMultRowMean F B + logMultTotMean F

/-- Double-centered log-multiplicity variance `V = (1/|F|²) ∑_{A,B} R_{AB}²`. -/
noncomputable def doubleCenteredVar (F : Finset (Finset α)) : ℝ :=
  (∑ A ∈ F, ∑ B ∈ F, (doubleCenteredEntry F A B) ^ 2) / ((F.card : ℝ) ^ 2)

/-- Gibbs' inequality: the Shannon entropy of any distribution on `F` is at most `log |F|`. -/
theorem shannonEntropy_le_log_card {β : Type*} (F : Finset β) (hF : F.Nonempty)
    (ν : β → ℝ) (hnonneg : ∀ S ∈ F, 0 ≤ ν S) (hsum : ∑ S ∈ F, ν S = 1) :
    shannonEntropy F ν ≤ Real.log (F.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hF.card_pos
  have hterm : ∀ S ∈ F, -ν S * Real.log (ν S) - ν S * Real.log (F.card : ℝ) ≤
      (1 : ℝ) / (F.card : ℝ) - ν S := by
    intro S hS
    rcases eq_or_lt_of_le (hnonneg S hS) with h0 | hpos
    · rw [← h0]
      simp only [neg_zero, zero_mul, sub_zero]
      exact div_nonneg zero_le_one hcard_pos.le
    · have hprod_pos : 0 < (F.card : ℝ) * ν S := mul_pos hcard_pos hpos
      have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos hprod_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hlhs : ν S * Real.log (1 / ((F.card : ℝ) * ν S)) =
          -ν S * Real.log (ν S) - ν S * Real.log (F.card : ℝ) := by
        rw [one_div, Real.log_inv, Real.log_mul hcard_pos.ne' hpos.ne']
        ring
      have hrhs : ν S * (1 / ((F.card : ℝ) * ν S) - 1) = (1 : ℝ) / (F.card : ℝ) - ν S := by
        field_simp [hcard_pos.ne', hpos.ne']
      linarith
  have hsum_le := Finset.sum_le_sum hterm
  have hlhs_sum : ∑ S ∈ F, (-ν S * Real.log (ν S) - ν S * Real.log (F.card : ℝ)) =
      shannonEntropy F ν - Real.log (F.card : ℝ) := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, shannonEntropy,
      neg_mul, Finset.sum_neg_distrib]
  have hrhs_sum : ∑ S ∈ F, ((1 : ℝ) / (F.card : ℝ) - ν S) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
    field_simp [hcard_pos.ne']
    ring
  linarith

/-- Any coupling's union entropy gain over independent sampling is bounded by the
independent union entropy gap `log |F| - H(ν₀)`. -/
theorem global_gain_le_indep_gap (F : Finset (Finset α)) (hF : F.Nonempty)
    (ν : Finset α → ℝ) (hnonneg : ∀ S ∈ F, 0 ≤ ν S) (hsum : ∑ S ∈ F, ν S = 1) :
    shannonEntropy F ν - shannonEntropy F (indepUnionLaw F) ≤
      Real.log (F.card : ℝ) - shannonEntropy F (indepUnionLaw F) := by
  linarith [shannonEntropy_le_log_card F hF ν hnonneg hsum]

end General

section Chain

/-- The `k`-th member `{0, ..., k - 1}` of the `N`-element chain on `Fin N`. -/
def chainSet (N : ℕ) (k : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun i => i < k

/-- The chain family `C_N = {∅, {0}, {0,1}, ..., {0, ..., N - 2}}`. -/
def chainFamily (N : ℕ) : Finset (Finset (Fin N)) :=
  Finset.univ.image (chainSet N)

theorem chainSet_union (N : ℕ) (a b : Fin N) :
    chainSet N a ∪ chainSet N b = chainSet N (max a b) := by
  ext i
  simp only [chainSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, lt_sup_iff]

theorem chainSet_injective (N : ℕ) : Function.Injective (chainSet N) := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : a ∈ chainSet N b := by simp [chainSet, hlt]
    rw [← hab] at hmem
    simp [chainSet] at hmem
  · have hmem : b ∈ chainSet N a := by simp [chainSet, hgt]
    rw [hab] at hmem
    simp [chainSet] at hmem

theorem chainFamily_card (N : ℕ) : (chainFamily N).card = N := by
  rw [chainFamily, Finset.card_image_of_injective _ (chainSet_injective N), Finset.card_univ,
    Fintype.card_fin]

theorem chainFamily_union_closed (N : ℕ) :
    ∀ X ∈ chainFamily N, ∀ Y ∈ chainFamily N, X ∪ Y ∈ chainFamily N := by
  intro X hX Y hY
  rw [chainFamily, Finset.mem_image] at hX hY ⊢
  rcases hX with ⟨a, -, rfl⟩
  rcases hY with ⟨b, -, rfl⟩
  exact ⟨max a b, Finset.mem_univ _, (chainSet_union N a b).symm⟩

private theorem card_max_eq (N : ℕ) (k : Fin N) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter fun p => max p.1 p.2 = k).card =
      2 * k.val + 1 := by
  let L := (Finset.univ : Finset (Fin N)).filter fun a => a ≤ k
  have hL : L.card = k.val + 1 := by
    have hbij : L.card = (Finset.range (k.val + 1)).card := by
      refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
      · intro a ha
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
      · intro a₁ _ a₂ _ h
        exact Fin.ext h
      · intro m hm
        have hlt : m < k.val + 1 := Finset.mem_range.mp hm
        refine ⟨⟨m, lt_of_le_of_lt (Nat.le_of_lt_succ hlt) k.isLt⟩, ?_, rfl⟩
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.le_of_lt_succ hlt
    rw [hbij, Finset.card_range]
  let S₁ := (Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 = k ∧ p.2 ≤ k
  let S₂ := (Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 < k ∧ p.2 = k
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact (ne_of_lt hp2.1) hp1.1
  have hunion : ((Finset.univ : Finset (Fin N × Fin N)).filter fun p => max p.1 p.2 = k) =
      S₁ ∪ S₂ := by
    ext ⟨a, b⟩
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab] at h
        subst h
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact Or.inl ⟨rfl, le_rfl⟩
        · exact Or.inr ⟨hlt, rfl⟩
      · rw [max_eq_left hba] at h
        subst h
        exact Or.inl ⟨rfl, hba⟩
    · rintro (⟨rfl, hle⟩ | ⟨hlt, rfl⟩)
      · exact max_eq_left hle
      · exact max_eq_right hlt.le
  have hS1 : S₁.card = k.val + 1 := by
    have : S₁.card = L.card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [S₁, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2
      · intro p₁ hp1 p₂ hp2 h
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Prod.ext (hp1.1.trans hp2.1.symm) h
      · intro b hb
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨(k, b), by simp [S₁, hb], rfl⟩
    rw [this, hL]
  have hS2 : S₂.card = k.val := by
    have : S₂.card = (Finset.range k.val).card := by
      refine Finset.card_bij (fun p _ => p.1.val) ?_ ?_ ?_
      · intro p hp
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_range.mpr hp.1
      · intro p₁ hp1 p₂ hp2 h
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Prod.ext (Fin.ext h) (hp1.2.trans hp2.2.symm)
      · intro m hm
        have hlt : m < k.val := Finset.mem_range.mp hm
        refine ⟨(⟨m, lt_trans hlt k.isLt⟩, k), ?_, rfl⟩
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt, trivial⟩
    rw [this, Finset.card_range]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2]
  omega

theorem chainFamily_unionMult (N : ℕ) (k : Fin N) :
    unionMult (chainFamily N) (chainSet N k) = 2 * k.val + 1 := by
  rw [unionMult, ← card_max_eq N k]
  symm
  refine Finset.card_bij (fun q _ => (chainSet N q.1, chainSet N q.2)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_filter, Finset.mem_product, chainFamily, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨⟨⟨q.1, rfl⟩, ⟨q.2, rfl⟩⟩, by rw [chainSet_union, hq]⟩
  · intro q₁ _ q₂ _ h
    exact Prod.ext (chainSet_injective N (congrArg Prod.fst h))
      (chainSet_injective N (congrArg Prod.snd h))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, chainFamily, Finset.mem_image,
      Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hun⟩
    refine ⟨(a, b), ?_, Prod.ext ha hb⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply chainSet_injective N
    rw [← chainSet_union, ha, hb, hun]

private theorem sum_odd_fin (N : ℕ) :
    ∑ k : Fin N, (2 * k.val + 1 : ℝ) = (N : ℝ) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- On the chain `C_N` (`N ≥ 1`), the independent union entropy gap is strictly less than `log 2`. -/
theorem chainFamily_entropy_gap_lt_log_two (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) - shannonEntropy (chainFamily N) (indepUnionLaw (chainFamily N)) <
      Real.log 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsum_w : ∑ k : Fin N, ((2 * k.val + 1 : ℝ) / ((N : ℝ) ^ 2)) = 1 := by
    rw [← Finset.sum_div, sum_odd_fin]
    field_simp [hN_pos.ne']
  have hgap : Real.log (N : ℝ) - shannonEntropy (chainFamily N) (indepUnionLaw (chainFamily N)) =
      ∑ k : Fin N, ((2 * k.val + 1 : ℝ) / ((N : ℝ) ^ 2)) *
        Real.log ((2 * k.val + 1 : ℝ) / (N : ℝ)) := by
    rw [shannonEntropy, sub_neg_eq_add]
    have himg : ∑ S ∈ chainFamily N,
          indepUnionLaw (chainFamily N) S * Real.log (indepUnionLaw (chainFamily N) S) =
        ∑ k : Fin N,
          indepUnionLaw (chainFamily N) (chainSet N k) *
            Real.log (indepUnionLaw (chainFamily N) (chainSet N k)) :=
      Finset.sum_image (fun a _ b _ h => chainSet_injective N h)
    rw [himg]
    have hlogN : Real.log (N : ℝ) =
        ∑ k : Fin N, ((2 * k.val + 1 : ℝ) / ((N : ℝ) ^ 2)) * Real.log (N : ℝ) := by
      rw [← Finset.sum_mul, hsum_w, one_mul]
    rw [hlogN, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [indepUnionLaw, chainFamily_card, chainFamily_unionMult]
    push_cast
    have hk_pos : (0 : ℝ) < 2 * (k.val : ℝ) + 1 := by positivity
    rw [Real.log_div hk_pos.ne' (pow_ne_zero 2 hN_pos.ne'),
      Real.log_pow, Real.log_div hk_pos.ne' hN_pos.ne']
    ring
  rw [hgap]
  have hlt : ∑ k : Fin N, ((2 * k.val + 1 : ℝ) / ((N : ℝ) ^ 2)) *
        Real.log ((2 * k.val + 1 : ℝ) / (N : ℝ)) <
      ∑ k : Fin N, ((2 * k.val + 1 : ℝ) / ((N : ℝ) ^ 2)) * Real.log 2 := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun k _ => ?_
    have hk_pos : (0 : ℝ) < 2 * (k.val : ℝ) + 1 := by positivity
    have hw_pos : (0 : ℝ) < (2 * (k.val : ℝ) + 1) / ((N : ℝ) ^ 2) :=
      div_pos hk_pos (pow_pos hN_pos 2)
    have hlt2 : (2 * (k.val : ℝ) + 1) / (N : ℝ) < 2 := by
      rw [div_lt_iff₀ hN_pos]
      have hk_lt : k.val + 1 ≤ N := k.isLt
      have : (2 * k.val + 1 : ℕ) < 2 * N := by omega
      exact_mod_cast this
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hk_pos hN_pos) hlt2) hw_pos
  calc
    _ < ∑ k : Fin N, ((2 * k.val + 1 : ℝ) / ((N : ℝ) ^ 2)) * Real.log 2 := hlt
    _ = (∑ k : Fin N, ((2 * k.val + 1 : ℝ) / ((N : ℝ) ^ 2))) * Real.log 2 := by
      rw [← Finset.sum_mul]
    _ = Real.log 2 := by rw [hsum_w, one_mul]

/-- Normalized global-coupling gain on the chain `C_N` (`N ≥ 2`) is strictly less than
`log 2 / log N`, ruling out any unconditional constant-fraction gain inequality. -/
theorem chainFamily_normalized_gain_lt (N : ℕ) (hN : 2 ≤ N)
    (ν : Finset (Fin N) → ℝ)
    (hnonneg : ∀ S ∈ chainFamily N, 0 ≤ ν S)
    (hsum : ∑ S ∈ chainFamily N, ν S = 1) :
    (shannonEntropy (chainFamily N) ν -
        shannonEntropy (chainFamily N) (indepUnionLaw (chainFamily N))) /
        Real.log (N : ℝ) <
      Real.log 2 / Real.log (N : ℝ) := by
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hne : (chainFamily N).Nonempty := by
    rw [← Finset.card_pos, chainFamily_card]
    omega
  have h1 := global_gain_le_indep_gap (chainFamily N) hne ν hnonneg hsum
  rw [chainFamily_card] at h1
  have h2 := chainFamily_entropy_gap_lt_log_two N (by omega)
  exact div_lt_div_of_pos_right (lt_of_le_of_lt h1 h2) hlog_pos

end Chain

section Powerset

/-- On the Boolean cube `P(Fin n)`, every element belongs to half of the sets. -/
theorem powerset_freq (n : ℕ) (i : Fin n) :
    2 * ((Finset.univ : Finset (Finset (Fin n))).filter fun X => i ∈ X).card =
      (Finset.univ : Finset (Finset (Fin n))).card := by
  let S_in := (Finset.univ : Finset (Finset (Fin n))).filter fun X => i ∈ X
  let S_out := (Finset.univ : Finset (Finset (Fin n))).filter fun X => i ∉ X
  have heq : S_in.card = S_out.card := by
    refine Finset.card_bij (fun X _ => X.erase i) ?_ ?_ ?_
    · intro X hX
      simp only [S_out, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact fun h => h.1 rfl
    · intro X₁ hX1 X₂ hX2 h
      simp only [S_in, Finset.mem_filter, Finset.mem_univ, true_and] at hX1 hX2
      rw [← Finset.insert_erase hX1, ← Finset.insert_erase hX2, h]
    · intro Y hY
      simp only [S_out, Finset.mem_filter, Finset.mem_univ, true_and] at hY
      exact ⟨insert i Y, by simp [S_in], Finset.erase_insert hY⟩
  have hsplit := (Finset.univ : Finset (Finset (Fin n))).card_filter_add_card_filter_not (fun X => i ∈ X)
  change S_in.card + S_out.card = _ at hsplit
  change 2 * S_in.card = _
  omega

/-- On `P(Fin n)`, the ordered union multiplicity of `S` is `3^|S|`. -/
theorem powerset_unionMult (n : ℕ) (S : Finset (Fin n)) :
    unionMult (Finset.univ : Finset (Finset (Fin n))) S = 3 ^ S.card := by
  rw [unionMult]
  have hbij : ((Finset.univ ×ˢ Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      fun p => p.1 ∪ p.2 = S).card = Fintype.card (S → Fin 3) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun p _ (x : S) =>
        if x.1 ∈ p.1 then (if x.1 ∈ p.2 then (2 : Fin 3) else 0) else 1)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro p₁ hp1 p₂ hp2 hf
      have h1 : p₁.1 ∪ p₁.2 = S := (Finset.mem_filter.mp hp1).2
      have h2 : p₂.1 ∪ p₂.2 = S := (Finset.mem_filter.mp hp2).2
      ext x
      · by_cases hx : x ∈ S
        · have hfx := congrFun hf ⟨x, hx⟩
          by_cases h1a : x ∈ p₁.1 <;> by_cases h1b : x ∈ p₁.2 <;>
            by_cases h2a : x ∈ p₂.1 <;> by_cases h2b : x ∈ p₂.2 <;>
            simp [h1a, h1b, h2a, h2b] at hfx ⊢
        · have ha1 : x ∉ p₁.1 := fun h => hx (h1 ▸ Finset.mem_union_left _ h)
          have ha2 : x ∉ p₂.1 := fun h => hx (h2 ▸ Finset.mem_union_left _ h)
          simp [ha1, ha2]
      · by_cases hx : x ∈ S
        · have hfx := congrFun hf ⟨x, hx⟩
          have hmem1 : x ∈ p₁.1 ∨ x ∈ p₁.2 := Finset.mem_union.mp (h1.symm ▸ hx)
          have hmem2 : x ∈ p₂.1 ∨ x ∈ p₂.2 := Finset.mem_union.mp (h2.symm ▸ hx)
          by_cases h1a : x ∈ p₁.1 <;> by_cases h1b : x ∈ p₁.2 <;>
            by_cases h2a : x ∈ p₂.1 <;> by_cases h2b : x ∈ p₂.2 <;>
            simp_all
        · have hb1 : x ∉ p₁.2 := fun h => hx (h1 ▸ Finset.mem_union_right _ h)
          have hb2 : x ∉ p₂.2 := fun h => hx (h2 ▸ Finset.mem_union_right _ h)
          simp [hb1, hb2]
    · intro f _
      let A : Finset (Fin n) := S.attach.filter (fun x => f x = 0 ∨ f x = 2) |>.map
        ⟨Subtype.val, Subtype.val_injective⟩
      let B : Finset (Fin n) := S.attach.filter (fun x => f x = 1 ∨ f x = 2) |>.map
        ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨(A, B), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
        ext x
        simp only [A, B, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
          true_and, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          generalize hfx : f ⟨x, hx⟩ = v
          fin_cases v
          · exact Or.inl ⟨hx, Or.inl hfx⟩
          · exact Or.inr ⟨hx, Or.inl hfx⟩
          · exact Or.inl ⟨hx, Or.inr hfx⟩
      · funext ⟨x, hx⟩
        have hA : x ∈ A ↔ f ⟨x, hx⟩ = 0 ∨ f ⟨x, hx⟩ = 2 := by
          simp [A, hx]
        have hB : x ∈ B ↔ f ⟨x, hx⟩ = 1 ∨ f ⟨x, hx⟩ = 2 := by
          simp [B, hx]
        generalize hfx : f ⟨x, hx⟩ = v
        fin_cases v <;> simp [hA, hB, hfx]
  rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

private noncomputable def centeredBit (n : ℕ) (i : Fin n) (A : Finset (Fin n)) : ℝ :=
  if i ∈ A then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

private def toggleEquiv (n : ℕ) (i : Fin n) : Finset (Fin n) ≃ Finset (Fin n) where
  toFun A := symmDiff A {i}
  invFun A := symmDiff A {i}
  left_inv A := symmDiff_symmDiff_cancel_right {i} A
  right_inv A := symmDiff_symmDiff_cancel_right {i} A

private theorem sum_centeredBit (n : ℕ) (i : Fin n) :
    ∑ A : Finset (Fin n), centeredBit n i A = 0 := by
  have hinv : ∑ A : Finset (Fin n), centeredBit n i (symmDiff A {i}) =
      ∑ A : Finset (Fin n), centeredBit n i A :=
    Fintype.sum_equiv (toggleEquiv n i) _ _ (fun _ => rfl)
  have hneg : ∀ A : Finset (Fin n), centeredBit n i (symmDiff A {i}) = -centeredBit n i A := by
    intro A
    by_cases h : i ∈ A <;> simp [centeredBit, Finset.mem_symmDiff, h]
  simp_rw [hneg, Finset.sum_neg_distrib] at hinv
  linarith

private theorem sum_centeredBit_mul (n : ℕ) (i j : Fin n) :
    ∑ A : Finset (Fin n), centeredBit n i A * centeredBit n j A =
      if i = j then ((2 : ℝ) ^ n) / 4 else 0 := by
  split_ifs with hij
  · subst hij
    have hsq : ∀ A : Finset (Fin n), centeredBit n i A * centeredBit n i A = (1 / 4 : ℝ) := by
      intro A
      by_cases h : i ∈ A <;> simp [centeredBit, h] <;> norm_num
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  · have hinv : ∑ A : Finset (Fin n),
        centeredBit n i (symmDiff A {i}) * centeredBit n j (symmDiff A {i}) =
        ∑ A : Finset (Fin n), centeredBit n i A * centeredBit n j A :=
      Fintype.sum_equiv (toggleEquiv n i) _ _ (fun _ => rfl)
    have hneg : ∀ A : Finset (Fin n),
        centeredBit n i (symmDiff A {i}) * centeredBit n j (symmDiff A {i}) =
          -(centeredBit n i A * centeredBit n j A) := by
      intro A
      have hj : j ∈ symmDiff A {i} ↔ j ∈ A := by
        simp [Finset.mem_symmDiff, Ne.symm hij]
      by_cases hi : i ∈ A <;> by_cases hjA : j ∈ A <;>
        simp [centeredBit, Finset.mem_symmDiff, hi, hj, hjA]
    simp_rw [hneg, Finset.sum_neg_distrib] at hinv
    linarith

private theorem union_card_centered (n : ℕ) (A B : Finset (Fin n)) :
    ((A ∪ B).card : ℝ) =
      ∑ i : Fin n,
        ((3 / 4 : ℝ) + (1 / 2 : ℝ) * centeredBit n i A + (1 / 2 : ℝ) * centeredBit n i B -
          centeredBit n i A * centeredBit n i B) := by
  have hcard : ((A ∪ B).card : ℝ) = ∑ i : Fin n, if i ∈ A ∪ B then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hcard]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
    simp [centeredBit, hA, hB] <;> norm_num

/-- On the Boolean cube `P(Fin n)`, the double-centered log-multiplicity matrix is
`R_{AB} = -(∑_i s_i(A) s_i(B)) log 3`. -/
theorem powerset_doubleCenteredEntry (n : ℕ) (A B : Finset (Fin n)) :
    doubleCenteredEntry (Finset.univ : Finset (Finset (Fin n))) A B =
      -(∑ i : Fin n, centeredBit n i A * centeredBit n i B) * Real.log 3 := by
  have hcard : ((Finset.univ : Finset (Finset (Fin n))).card : ℝ) = (2 : ℝ) ^ n := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    push_cast
    rfl
  have h2pos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hc : ∀ X Y : Finset (Fin n),
      logMultMatrix (Finset.univ : Finset (Finset (Fin n))) X Y =
        ((X ∪ Y).card : ℝ) * Real.log 3 := by
    intro X Y
    simp only [logMultMatrix, powerset_unionMult, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hrow : ∀ X : Finset (Fin n),
      logMultRowMean (Finset.univ : Finset (Finset (Fin n))) X =
        (∑ i : Fin n, ((3 / 4 : ℝ) + (1 / 2 : ℝ) * centeredBit n i X)) * Real.log 3 := by
    intro X
    rw [logMultRowMean, hcard]
    simp_rw [hc, ← Finset.sum_mul, union_card_centered]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        ∑ Y : Finset (Fin n),
          ((3 / 4 : ℝ) + (1 / 2 : ℝ) * centeredBit n i X + (1 / 2 : ℝ) * centeredBit n i Y -
            centeredBit n i X * centeredBit n i Y) =
        ((2 : ℝ) ^ n) * ((3 / 4 : ℝ) + (1 / 2 : ℝ) * centeredBit n i X) := by
      intro i
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        ← Finset.mul_sum, sum_centeredBit, mul_zero, add_zero, sub_zero, Finset.card_univ,
        Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    field_simp [h2pos]
  have htot : logMultTotMean (Finset.univ : Finset (Finset (Fin n))) =
      (∑ _i : Fin n, (3 / 4 : ℝ)) * Real.log 3 := by
    rw [logMultTotMean, hcard]
    simp_rw [hrow, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        ∑ X : Finset (Fin n), ((3 / 4 : ℝ) + (1 / 2 : ℝ) * centeredBit n i X) =
          ((2 : ℝ) ^ n) * (3 / 4 : ℝ) := by
      intro i
      simp only [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, sum_centeredBit,
        mul_zero, add_zero, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl
    simp_rw [hinner, ← Finset.mul_sum]
    field_simp [h2pos]
  rw [doubleCenteredEntry, hc, hrow A, hrow B, htot, union_card_centered]
  have hcomb :
      (∑ i : Fin n,
          ((3 / 4 : ℝ) + (1 / 2 : ℝ) * centeredBit n i A + (1 / 2 : ℝ) * centeredBit n i B -
            centeredBit n i A * centeredBit n i B)) -
        (∑ i : Fin n, ((3 / 4 : ℝ) + (1 / 2 : ℝ) * centeredBit n i A)) -
        (∑ i : Fin n, ((3 / 4 : ℝ) + (1 / 2 : ℝ) * centeredBit n i B)) +
        (∑ _i : Fin n, (3 / 4 : ℝ)) =
      -(∑ i : Fin n, centeredBit n i A * centeredBit n i B) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  calc
    _ = ((∑ i : Fin n,
            ((3 / 4 : ℝ) + (1 / 2 : ℝ) * centeredBit n i A + (1 / 2 : ℝ) * centeredBit n i B -
              centeredBit n i A * centeredBit n i B)) -
          (∑ i : Fin n, ((3 / 4 : ℝ) + (1 / 2 : ℝ) * centeredBit n i A)) -
          (∑ i : Fin n, ((3 / 4 : ℝ) + (1 / 2 : ℝ) * centeredBit n i B)) +
          (∑ _i : Fin n, (3 / 4 : ℝ))) * Real.log 3 := by ring
    _ = _ := by rw [hcomb]

/-- Exact double-centered log-multiplicity variance on `P(Fin n)`:
`V(P(Fin n)) = (n / 16) * (log 3)^2`. -/
theorem powerset_doubleCenteredVar (n : ℕ) :
    doubleCenteredVar (Finset.univ : Finset (Finset (Fin n))) =
      ((n : ℝ) / 16) * (Real.log 3) ^ 2 := by
  have hcard : ((Finset.univ : Finset (Finset (Fin n))).card : ℝ) = (2 : ℝ) ^ n := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    push_cast
    rfl
  have h2pos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  rw [doubleCenteredVar, hcard]
  simp_rw [powerset_doubleCenteredEntry, neg_mul, neg_sq, mul_pow, ← Finset.sum_mul]
  have hsum_sq :
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          (∑ i : Fin n, centeredBit n i A * centeredBit n i B) ^ 2 =
        (n : ℝ) * ((2 : ℝ) ^ n) ^ 2 / 16 := by
    have hexpand : ∀ A B : Finset (Fin n),
        (∑ i : Fin n, centeredBit n i A * centeredBit n i B) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            (centeredBit n i A * centeredBit n j A) *
              (centeredBit n i B * centeredBit n j B) := by
      intro A B
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hexpand]
    calc
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), ∑ i : Fin n, ∑ j : Fin n,
          (centeredBit n i A * centeredBit n j A) * (centeredBit n i B * centeredBit n j B)
        = ∑ i : Fin n, ∑ j : Fin n,
            (∑ A : Finset (Fin n), centeredBit n i A * centeredBit n j A) *
              (∑ B : Finset (Fin n), centeredBit n i B * centeredBit n j B) := by
          trans (∑ A : Finset (Fin n), ∑ i : Fin n, ∑ j : Fin n,
              (centeredBit n i A * centeredBit n j A) *
                (∑ B : Finset (Fin n), centeredBit n i B * centeredBit n j B))
          · refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ i : Fin n, (((2 : ℝ) ^ n) / 4) * (((2 : ℝ) ^ n) / 4) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [sum_centeredBit_mul]
          simp
      _ = (n : ℝ) * ((2 : ℝ) ^ n) ^ 2 / 16 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [hsum_sq]
  field_simp [h2pos]

/-- Jiang's frequency boost `V / (16 * (log N)^2)` decays as `O(1 / n)` on `P(Fin n)`
even though `p(P(Fin n)) = 1/2` is constant. -/
theorem powerset_jiang_boost (n : ℕ) (hn : 1 ≤ n) :
    doubleCenteredVar (Finset.univ : Finset (Finset (Fin n))) /
        (16 * (Real.log ((Finset.univ : Finset (Finset (Fin n))).card : ℝ)) ^ 2) =
      (Real.log 3) ^ 2 / (256 * (n : ℝ) * (Real.log 2) ^ 2) := by
  have hcard : ((Finset.univ : Finset (Finset (Fin n))).card : ℝ) = (2 : ℝ) ^ n := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    push_cast
    rfl
  have hn_pos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  rw [powerset_doubleCenteredVar, hcard, Real.log_pow]
  field_simp [hn_pos, hlog2]
  ring

end Powerset

#print axioms shannonEntropy_le_log_card
#print axioms global_gain_le_indep_gap
#print axioms chainFamily_union_closed
#print axioms chainFamily_unionMult
#print axioms chainFamily_entropy_gap_lt_log_two
#print axioms chainFamily_normalized_gain_lt
#print axioms powerset_freq
#print axioms powerset_unionMult
#print axioms powerset_doubleCenteredVar
#print axioms powerset_jiang_boost

end Frankl
