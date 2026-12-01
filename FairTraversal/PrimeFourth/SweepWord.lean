module

public import FairTraversal.PrimeFourth.SweepLabel

/-!
# Sweep words (paper, Lemma 4.3 and Proposition 4.4)

Pure combinatorics over `ZMod p`. For `f j = lam * j + mu * (j * (j - 1) / 2)`, not identically
zero, and any `τ` there is a signed word of length `p ^ 2 - 1` whose `p ^ 2` prefixes have
pairwise distinct labels:

* if some signs `ε : ZMod p → ℤˣ` have nonzero drift `τ + ∑ ε j • f (j - i)` at every phase `i`,
  the word `signWord` of `p` sweeps of positive joins (Proposition 4.4, first case);
* signs exist except when `mu = τ = 0`, or `p = 5`, `τ = 0`, `2 * lam = mu` (Lemma 4.3);
* `mu = τ = 0`: the word `linearWord` (`p` levels of `p - 1` positive transitions and one
  negative transition);
* `p = 5`, `τ = 0`, `2 * lam = mu`: the 24-letter word `exceptionalWord`.

The identities `parabola_pair` and `parabola_triple` are ported from
`programs/gillibert/PrimeFourthMaximal.lean` (`pair_drift`, `triple_drift`) of the
`lnv-louis/math` repository.
-/

@[expose] public section

namespace FairTraversal

/-- `f j = lam * j + mu * binom(j, 2)`; in the paper `lam = L (N δ)` and `mu = L (N² δ)`. -/
def quadFun (p : ℕ) [Fact p.Prime] (lam mu : ZMod p) : ZMod p → ZMod p :=
  fun j => lam * j + mu * (j * (j - 1) / 2)

/-- The drift at phase `i` of a sweep with displacement signs `ε` (paper: `s_i`). -/
def drift (p : ℕ) [NeZero p] (f : ZMod p → ZMod p) (τ : ZMod p) (ε : ZMod p → ℤˣ)
    (i : ZMod p) : ZMod p :=
  τ + ∑ j : ZMod p, ((ε j : ℤˣ) : ℤ) • f (j - i)

/-- `p` sweeps of positive joins with displacement sign `ε j` at phase `j`, last join omitted. -/
def signWord (p : ℕ) (ε : ZMod p → ℤˣ) : List (ℤˣ × ℤˣ) :=
  (List.range (p * p - 1)).map fun n => (ε (n : ZMod p), 1)

/-- `p` levels of `p - 1` transitions `(+, +)`, separated by single transitions `(-, -)`. -/
def linearWord (p : ℕ) : List (ℤˣ × ℤˣ) :=
  (List.replicate (p - 1) (List.replicate (p - 1) ((1 : ℤˣ), (1 : ℤˣ)) ++ [(-1, -1)])).flatten ++
    List.replicate (p - 1) (1, 1)

/-- The exceptional word for `p = 5` (paper, after Lemma 4.3); the codes `0, 1, 2, 3` of the paper
are `(+, +), (+, -), (-, +), (-, -)`. -/
def exceptionalWord : List (ℤˣ × ℤˣ) :=
  [(1, 1), (1, 1), (1, 1), (1, 1), (-1, 1), (1, 1), (1, 1), (1, 1), (-1, -1), (-1, -1), (1, -1),
    (1, 1), (1, -1), (1, -1), (1, -1), (-1, -1), (1, -1), (-1, 1), (1, 1), (-1, 1), (-1, -1),
    (1, 1), (-1, 1), (1, -1)]

/-! ### Helpers: words indexed by `List.range` -/

private theorem sw_natCast_ne_zero (p : ℕ) [Fact p.Prime] (k : ℕ) (hk0 : 0 < k) (hkp : k < p) :
    ((k : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd hk0 h) (by omega)

private theorem sw_two_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hpp : p.Prime := Fact.out
  have h2 := hpp.two_le
  exact_mod_cast sw_natCast_ne_zero p 2 (by norm_num) (by omega)

private theorem sw_five_le {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : 5 ≤ p := by
  by_contra h
  have h4 : p ≤ 4 := by omega
  have h1 := hp.two_le
  interval_cases p
  · exact h2 rfl
  · exact h3 rfl
  · exact absurd hp (by norm_num)

private theorem sw_totalPhase_append_singleton (ws : List (ℤˣ × ℤˣ)) (w : ℤˣ × ℤˣ) :
    totalPhase (ws ++ [w]) = totalPhase ws + ((w.2 : ℤˣ) : ℤ) := by
  simp [totalPhase]

private theorem sw_zip_scanl_append_singleton (ws : List (ℤˣ × ℤˣ)) (w : ℤˣ × ℤˣ) (a : ℤ) :
    (ws ++ [w]).zip ((ws ++ [w]).scanl (fun φ w => φ + ((w.2 : ℤˣ) : ℤ)) a) =
      ws.zip (ws.scanl (fun φ w => φ + ((w.2 : ℤˣ) : ℤ)) a) ++ [(w, a + totalPhase ws)] := by
  induction ws generalizing a with
  | nil => simp [totalPhase]
  | cons v ws ih =>
    rw [List.cons_append, List.scanl_cons, List.zip_cons_cons, ih, List.scanl_cons,
      List.zip_cons_cons]
    simp [totalPhase, add_assoc]

/-- The phases of a word given by its letters `g 0, …, g (n - 1)`. -/
private theorem sw_zip_phases_range (g : ℕ → ℤˣ × ℤˣ) (n : ℕ) :
    ((List.range n).map g).zip (phases ((List.range n).map g)) =
      (List.range n).map fun k => (g k, totalPhase ((List.range k).map g)) := by
  induction n with
  | zero => simp [phases]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, phases,
      sw_zip_scanl_append_singleton, zero_add, List.map_append, List.map_singleton]
    congr 1

private theorem sw_list_sum_range {A : Type*} [AddCommMonoid A] (F : ℕ → A) (n : ℕ) :
    ((List.range n).map F).sum = ∑ k ∈ Finset.range n, F k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The label of a word given by its letters `g 0, …, g (n - 1)`. -/
private theorem sw_sweepLabel_range (p : ℕ) (f : ZMod p → ZMod p) (τ : ZMod p)
    (g : ℕ → ℤˣ × ℤˣ) (n : ℕ) :
    sweepLabel p f τ ((List.range n).map g) =
      ((totalPhase ((List.range n).map g) : ZMod p),
        ∑ k ∈ Finset.range n, (((g k).1 : ℤˣ) : ℤ) •
          f ((totalPhase ((List.range k).map g) - totalPhase ((List.range n).map g) : ℤ) :
            ZMod p) +
        ((totalPhase ((List.range n).map g) / (p : ℤ) : ℤ) : ZMod p) * τ) := by
  rw [sweepLabel, sw_zip_phases_range, List.map_map, ← sw_list_sum_range]
  rfl

private theorem sw_inits_eq {α : Type*} (l : List α) :
    l.inits = (List.range (l.length + 1)).map fun n => l.take n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.inits_cons, ih, List.length_cons, List.map_map]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

/-- The labels of the prefixes are distinct if the label determines the length of the prefix. -/
private theorem sw_nodup_inits_map {α β : Type*} (l : List α) (F : List α → β)
    (h : ∀ n ≤ l.length, ∀ m ≤ l.length, F (l.take n) = F (l.take m) → n = m) :
    (l.inits.map F).Nodup := by
  rw [sw_inits_eq, List.map_map]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro n hn m hm hF
  have hn' := List.mem_range.mp hn
  have hm' := List.mem_range.mp hm
  exact h n (by omega) m (by omega) hF

/-! ### Helpers: the sign word -/

private theorem sw_flatMap_singleton {α β : Type*} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih, List.map_cons, List.singleton_append]

private theorem sw_signWord_eq (p : ℕ) (ε : ZMod p → ℤˣ) :
    signWord p ε = (List.range (p * p - 1)).map fun k : ℕ => (ε (k : ZMod p), (1 : ℤˣ)) := by
  simp [signWord, sw_flatMap_singleton]

private theorem sw_sum_sq_three : ∑ j : ZMod 3, j ^ 2 = 2 := by decide

private theorem sw_totalPhase_signs (p : ℕ) (ε : ZMod p → ℤˣ) (n : ℕ) :
    totalPhase ((List.range n).map fun k : ℕ => (ε (k : ZMod p), (1 : ℤˣ))) = n := by
  induction n with
  | zero => simp [totalPhase]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sw_totalPhase_append_singleton, ih]
    simp

private theorem sw_sweepLabel_signWord (p : ℕ) (f : ZMod p → ZMod p) (τ : ZMod p)
    (ε : ZMod p → ℤˣ) (n : ℕ) (hn : n ≤ p * p - 1) :
    sweepLabel p f τ ((signWord p ε).take n) =
      ((n : ZMod p),
        ∑ k ∈ Finset.range n, ((ε (k : ZMod p) : ℤˣ) : ℤ) • f ((k : ZMod p) - n) +
          ((n / p : ℕ) : ZMod p) * τ) := by
  have h1 : (signWord p ε).take n =
      (List.range n).map fun k : ℕ => (ε (k : ZMod p), (1 : ℤˣ)) := by
    rw [sw_signWord_eq, ← List.map_take, List.take_range, min_eq_left hn]
  rw [h1, sw_sweepLabel_range]
  simp only [sw_totalPhase_signs]
  rw [Prod.mk.injEq]
  refine ⟨by simp, ?_⟩
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rfl
  · congr 1
    norm_cast

/-- A sum of a `p`-periodic function over `r` periods and a rest. -/
private theorem sw_sum_range_period {p : ℕ} [NeZero p] (H : ZMod p → ZMod p) (r i : ℕ) :
    ∑ k ∈ Finset.range (p * r + i), H (k : ZMod p) =
      r * ∑ j : ZMod p, H j + ∑ k ∈ Finset.range i, H (k : ZMod p) := by
  have hfull : ∑ k ∈ Finset.range p, H (k : ZMod p) = ∑ j : ZMod p, H j := by
    refine Finset.sum_nbij' (fun k => (k : ZMod p)) ZMod.val ?_ ?_ ?_ ?_ ?_
    · intros
      exact Finset.mem_univ _
    · intro j _
      exact Finset.mem_range.mpr (ZMod.val_lt j)
    · intro k hk
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    · intro j _
      exact ZMod.natCast_zmod_val j
    · intros
      rfl
  induction r with
  | zero => simp
  | succ r ih =>
    have e : p * (r + 1) + i = p + (p * r + i) := by ring
    have hper : ∀ x : ℕ, H ((p + x : ℕ) : ZMod p) = H (x : ZMod p) := by
      intro x
      simp
    rw [e, Finset.sum_range_add, hfull]
    simp only [hper, ih]
    push_cast
    ring

/-! ### Helpers: the linear word -/

/-- The letters of the linear word. -/
private def swLin (p k : ℕ) : ℤˣ × ℤˣ := if k % p = p - 1 then (-1, -1) else (1, 1)

/-- The phase after `n` letters of the linear word. -/
private def swP (p n : ℕ) : ℕ := (n / p) * (p - 2) + n % p

private theorem sw_block (p : ℕ) (hp : 0 < p) :
    (List.range p).map (swLin p) = List.replicate (p - 1) ((1 : ℤˣ), (1 : ℤˣ)) ++ [(-1, -1)] := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [List.range_succ, List.map_append, List.map_singleton, Nat.add_sub_cancel]
  congr 1
  · refine List.eq_replicate_iff.mpr ⟨by simp, fun b hb => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    have hk' := List.mem_range.mp hk
    have hne : k % (q + 1) ≠ q := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp [swLin, hne]
  · simp [swLin]

private theorem sw_blocks (p : ℕ) (hp : 0 < p) (v : ℕ) :
    (List.range (v * p)).map (swLin p) =
      (List.replicate v (List.replicate (p - 1) ((1 : ℤˣ), (1 : ℤˣ)) ++ [(-1, -1)])).flatten := by
  induction v with
  | zero => simp
  | succ v ih =>
    have e : (v + 1) * p = p + v * p := by ring
    rw [e, List.range_add, List.map_append, List.map_map, sw_block p hp, List.replicate_succ,
      List.flatten_cons, ← ih]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp [swLin]

private theorem sw_linearWord_eq (p : ℕ) (hp : 0 < p) :
    linearWord p = (List.range (p * p - 1)).map (swLin p) := by
  have e : p * p - 1 = (p - 1) * p + (p - 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [e, List.range_add, List.map_append, sw_blocks p hp, linearWord, List.map_map]
  congr 1
  symm
  refine List.eq_replicate_iff.mpr ⟨by simp, fun b hb => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
  have hk' := List.mem_range.mp hk
  have hne : k % p ≠ p - 1 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp [swLin, hne]

private theorem sw_div_mod_succ (p n : ℕ) (hp : 0 < p) :
    (n % p = p - 1 → (n + 1) / p = n / p + 1 ∧ (n + 1) % p = 0) ∧
      (n % p ≠ p - 1 → (n + 1) / p = n / p ∧ (n + 1) % p = n % p + 1) := by
  have h := Nat.div_add_mod n p
  have hlt := Nat.mod_lt n hp
  constructor
  · intro h1
    rw [Nat.div_mod_unique hp]
    refine ⟨?_, hp⟩
    rw [mul_add]
    omega
  · intro h1
    rw [Nat.div_mod_unique hp]
    constructor <;> omega

private theorem sw_lin_step (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    (swLin p n = (1, 1) ∧ swP p (n + 1) = swP p n + 1 ∧ (n + 1) / p = n / p) ∨
      (swLin p n = (-1, -1) ∧ swP p (n + 1) + 1 = swP p n ∧ (n + 1) / p = n / p + 1) := by
  obtain ⟨hA, hB⟩ := sw_div_mod_succ p n (by omega)
  by_cases h : n % p = p - 1
  · obtain ⟨h1, h2⟩ := hA h
    refine Or.inr ⟨by simp [swLin, h], ?_, h1⟩
    rw [swP, swP, h1, h2, h, add_mul]
    omega
  · obtain ⟨h1, h2⟩ := hB h
    refine Or.inl ⟨by simp [swLin, h], ?_, h1⟩
    rw [swP, swP, h1, h2]
    omega

private theorem sw_totalPhase_lin (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    totalPhase ((List.range n).map (swLin p)) = (swP p n : ℤ) := by
  induction n with
  | zero => simp [totalPhase, swP]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sw_totalPhase_append_singleton, ih]
    rcases sw_lin_step p hp n with ⟨hs, h2, -⟩ | ⟨hs, h2, -⟩
    · simp only [hs, Units.val_one]
      omega
    · simp only [hs, Units.val_neg, Units.val_one]
      omega

/-- With `e k = ±1` the sign of the `k`-th letter and `P k` the phase before it:
`∑ e k = P n` and `2 ∑ e k * P k = P n * (P n - 1) - 2 * (n / p)`. -/
private theorem sw_lin_sums (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    (∑ k ∈ Finset.range n, ((((swLin p k).1 : ℤˣ) : ℤ) : ZMod p)) = (swP p n : ZMod p) ∧
      2 * (∑ k ∈ Finset.range n, ((((swLin p k).1 : ℤˣ) : ℤ) : ZMod p) * (swP p k : ZMod p)) =
        (swP p n : ZMod p) * ((swP p n : ZMod p) - 1) - 2 * ((n / p : ℕ) : ZMod p) := by
  induction n with
  | zero => simp [swP]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih1, mul_add, ih2]
    rcases sw_lin_step p hp n with ⟨hs, h2, h3⟩ | ⟨hs, h2, h3⟩
    · have h2' : (swP p (n + 1) : ZMod p) = swP p n + 1 := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) h2
      rw [hs, h3, h2']
      refine ⟨?_, ?_⟩
      · simp only [Units.val_one, Int.cast_one]
      · simp only [Units.val_one, Int.cast_one]
        ring
    · have h2' : (swP p n : ZMod p) = swP p (n + 1) + 1 := by
        exact_mod_cast (congrArg (Nat.cast : ℕ → ZMod p) h2).symm
      rw [hs, h3, h2']
      refine ⟨?_, ?_⟩ <;> simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
        Nat.cast_add, Nat.cast_one] <;> ring

/-! ### Helpers: squares -/

private theorem sw_isSquare_of_mul_sq {F : Type*} [Field F] {x t s : F} (ht : t ≠ 0)
    (h : x * t ^ 2 = s * s) : IsSquare x := by
  refine ⟨s / t, ?_⟩
  field_simp
  linear_combination h

theorem length_signWord (p : ℕ) (hp : 0 < p) (ε : ZMod p → ℤˣ) : (signWord p ε).length + 1 = p ^ 2 := by
  have := Nat.mul_pos hp hp
  rw [sw_signWord_eq]
  simp only [List.length_map, List.length_range]
  rw [sq]
  omega

theorem length_linearWord (p : ℕ) (hp : 0 < p) : (linearWord p).length + 1 = p ^ 2 := by
  have := Nat.mul_pos hp hp
  rw [sw_linearWord_eq p hp]
  simp only [List.length_map, List.length_range]
  rw [sq]
  omega

/-! ### The sign word -/

/-- The label of the prefix of length `n = r p + i` of the sign word: phase `i`, value
`offset i + r * drift i`, where `offset i` is the value after the first `i` letters. -/
theorem sweepLabel_signWord_take (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) (τ : ZMod p)
    (ε : ZMod p → ℤˣ) (n : ℕ) (hn : n < p * p) :
    sweepLabel p f τ ((signWord p ε).take n) =
      ((n : ZMod p),
        (sweepLabel p f τ ((signWord p ε).take (n % p))).2 +
          ((n / p : ℕ) : ZMod p) * drift p f τ ε (n : ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hpp : p ≤ p * p - 1 := by
    have h1 : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp.two_le
    have h2 := hp.two_le
    omega
  have hmod : n % p < p := Nat.mod_lt _ hp.pos
  rw [sw_sweepLabel_signWord p f τ ε n (by omega),
    sw_sweepLabel_signWord p f τ ε (n % p) (by omega)]
  have hcast : ((n % p : ℕ) : ZMod p) = n := ZMod.natCast_mod n p
  have hsum := sw_sum_range_period (fun x => ((ε x : ℤˣ) : ℤ) • f (x - n)) (n / p) (n % p)
  rw [Nat.div_add_mod n p] at hsum
  simp only [hcast, Nat.div_eq_of_lt hmod, Nat.cast_zero, zero_mul, add_zero]
  rw [Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [hsum, drift]
  ring

/-- **Sweeps with nonzero drift** (paper, Proposition 4.4, first case). -/
theorem signWord_labels_nodup (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) (τ : ZMod p)
    (ε : ZMod p → ℤˣ) (h : ∀ i, drift p f τ ε i ≠ 0) :
    ((signWord p ε).inits.map (sweepLabel p f τ)).Nodup := by
  have hp : p.Prime := Fact.out
  have hlen : (signWord p ε).length = p * p - 1 := by simp [sw_signWord_eq]
  have hpos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  refine sw_nodup_inits_map _ _ fun n hn m hm hF => ?_
  rw [hlen] at hn hm
  have hn' : n < p * p := by omega
  have hm' : m < p * p := by omega
  rw [sweepLabel_signWord_take p f τ ε n hn', sweepLabel_signWord_take p f τ ε m hm',
    Prod.mk.injEq] at hF
  obtain ⟨h1, h2⟩ := hF
  have hmod : n % p = m % p := (ZMod.natCast_eq_natCast_iff' n m p).mp h1
  rw [hmod, ← h1] at h2
  have h3 : ((n / p : ℕ) : ZMod p) = ((m / p : ℕ) : ZMod p) :=
    mul_right_cancel₀ (h _) (add_left_cancel h2)
  have h4 : n / p = m / p := by
    have h5 := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h3
    rwa [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn'),
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hm')] at h5
  rw [← Nat.div_add_mod n p, ← Nat.div_add_mod m p, h4, hmod]

/-! ### The linear word -/

/-- The label of the prefix of length `n` of the linear word for `f j = lam * j`, `τ = 0`: with
`Φ = (n / p) * (p - 2) + n % p` the final phase, the label is
`(Φ, -lam * (n / p + Φ * (Φ + 1) / 2))`. -/
theorem sweepLabel_linearWord_take (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (lam : ZMod p) (n : ℕ)
    (hn : n < p * p) :
    sweepLabel p (quadFun p lam 0) 0 ((linearWord p).take n) =
      ((((n / p) * (p - 2) + n % p : ℕ) : ZMod p),
        -lam * (((n / p : ℕ) : ZMod p) +
          (((n / p) * (p - 2) + n % p : ℕ) : ZMod p) *
            ((((n / p) * (p - 2) + n % p : ℕ) : ZMod p) + 1) / 2)) := by
  have hp : p.Prime := Fact.out
  have hp2' : 2 ≤ p := hp.two_le
  have h2 : (2 : ZMod p) ≠ 0 := sw_two_ne_zero p hp2
  change sweepLabel p (quadFun p lam 0) 0 ((linearWord p).take n) =
    (((swP p n : ℕ) : ZMod p), -lam * (((n / p : ℕ) : ZMod p) +
      ((swP p n : ℕ) : ZMod p) * (((swP p n : ℕ) : ZMod p) + 1) / 2))
  have h1 : (linearWord p).take n = (List.range n).map (swLin p) := by
    rw [sw_linearWord_eq p hp.pos, ← List.map_take, List.take_range, min_eq_left (by omega)]
  rw [h1, sw_sweepLabel_range]
  simp only [sw_totalPhase_lin p hp2']
  obtain ⟨hB, hA⟩ := sw_lin_sums p hp2' n
  have hsum : ∑ k ∈ Finset.range n, (((swLin p k).1 : ℤˣ) : ℤ) •
      quadFun p lam 0 (((swP p k : ℤ) - (swP p n : ℤ) : ℤ) : ZMod p) =
      lam * (∑ k ∈ Finset.range n, ((((swLin p k).1 : ℤˣ) : ℤ) : ZMod p) * (swP p k : ZMod p)) -
        lam * (swP p n : ZMod p) *
          (∑ k ∈ Finset.range n, ((((swLin p k).1 : ℤˣ) : ℤ) : ZMod p)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmul_eq_mul, quadFun]
    push_cast
    ring
  rw [Prod.mk.injEq]
  refine ⟨by simp, ?_⟩
  rw [hsum, hB, mul_zero, add_zero]
  have hD : (swP p n : ZMod p) * ((swP p n : ZMod p) + 1) / 2 * 2 =
      (swP p n : ZMod p) * ((swP p n : ZMod p) + 1) := div_mul_cancel₀ _ h2
  generalize (swP p n : ZMod p) * ((swP p n : ZMod p) + 1) / 2 = D at hD ⊢
  refine mul_right_cancel₀ h2 ?_
  linear_combination lam * hA + lam * hD

/-- **Linear case with `τ = 0`** (paper, Proposition 4.4, last case). -/
theorem linearWord_labels_nodup (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (lam : ZMod p)
    (hlam : lam ≠ 0) :
    ((linearWord p).inits.map (sweepLabel p (quadFun p lam 0) 0)).Nodup := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hlen : (linearWord p).length = p * p - 1 := by
    have h := length_linearWord p hp.pos
    rw [sq] at h
    omega
  refine sw_nodup_inits_map _ _ fun n hn m hm hF => ?_
  rw [hlen] at hn hm
  have hn' : n < p * p := by omega
  have hm' : m < p * p := by omega
  rw [sweepLabel_linearWord_take p hp2 lam n hn', sweepLabel_linearWord_take p hp2 lam m hm',
    Prod.mk.injEq] at hF
  obtain ⟨h1, h2⟩ := hF
  rw [h1] at h2
  have h3 : ((n / p : ℕ) : ZMod p) = ((m / p : ℕ) : ZMod p) :=
    add_right_cancel (mul_left_cancel₀ (neg_ne_zero.mpr hlam) h2)
  have h4 : n / p = m / p := by
    have h5 := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h3
    rwa [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn'),
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hm')] at h5
  have h5 : ((n % p : ℕ) : ZMod p) = ((m % p : ℕ) : ZMod p) := by
    rw [h4] at h1
    push_cast at h1
    exact add_left_cancel h1
  have h6 : n % p = m % p := by
    have h7 := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h5
    rwa [Nat.mod_mod, Nat.mod_mod] at h7
  rw [← Nat.div_add_mod n p, ← Nat.div_add_mod m p, h4, h6]

/-! ### The exceptional word -/

/-- The phases from a start value, by structural recursion (`List.scanl` does not reduce in the
kernel, so `decide` needs this form). -/
def phasesFrom : ℤ → List (ℤˣ × ℤˣ) → List ℤ
  | φ, [] => [φ]
  | φ, w :: ws => φ :: phasesFrom (φ + ((w.2 : ℤˣ) : ℤ)) ws

theorem phases_eq_phasesFrom (ws : List (ℤˣ × ℤˣ)) : phases ws = phasesFrom 0 ws := by
  unfold phases
  generalize (0 : ℤ) = φ
  induction ws generalizing φ with
  | nil => rw [List.scanl_nil, phasesFrom]
  | cons w ws ih => rw [List.scanl_cons, ih, phasesFrom]

/-- `sweepLabel` with `phasesFrom` in place of `phases`. -/
def sweepLabelC (p : ℕ) (f : ZMod p → ZMod p) (τ : ZMod p) (ws : List (ℤˣ × ℤˣ)) :
    ZMod p × ZMod p :=
  ((totalPhase ws : ZMod p),
    ((ws.zip (phasesFrom 0 ws)).map fun wφ =>
      ((wφ.1.1 : ℤˣ) : ℤ) • f ((wφ.2 - totalPhase ws : ℤ) : ZMod p)).sum +
      ((totalPhase ws / (p : ℤ) : ℤ) : ZMod p) * τ)

theorem sweepLabel_eq_sweepLabelC (p : ℕ) (f : ZMod p → ZMod p) (τ : ZMod p) :
    sweepLabel p f τ = sweepLabelC p f τ := by
  funext ws
  unfold sweepLabel sweepLabelC
  rw [phases_eq_phasesFrom]

/-- The closed, division-free form of `exceptionalWord_labels_nodup`, checked by `decide`. -/
theorem exceptionalWord_labels_nodup_aux :
    ∀ mu : ZMod 5, mu ≠ 0 →
      (exceptionalWord.inits.map
        (sweepLabelC 5 (fun j => 3 * mu * j + mu * (j * (j - 1) * 3)) 0)).Nodup := by
  decide

/-- The 24-letter word for `p = 5`, `τ = 0`, `f = mu * (j ^ 2 / 2)` (a finite check). -/
theorem exceptionalWord_labels_nodup [Fact (Nat.Prime 5)] (lam mu : ZMod 5) (hmu : mu ≠ 0)
    (h : 2 * lam = mu) :
    (exceptionalWord.inits.map (sweepLabel 5 (quadFun 5 lam mu) 0)).Nodup := by
  have h5 : (5 : ZMod 5) = 0 := by exact_mod_cast ZMod.natCast_self 5
  have hlam : lam = 3 * mu := by linear_combination 3 * h - lam * h5
  have hinv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by linear_combination h5)
  have hq : quadFun 5 lam mu = fun j => 3 * mu * j + mu * (j * (j - 1) * 3) := by
    funext j
    rw [quadFun, div_eq_mul_inv, hinv, hlam]
  rw [hq, sweepLabel_eq_sweepLabelC]
  exact exceptionalWord_labels_nodup_aux mu hmu

/-! ### Existence of signs (paper, Lemma 4.3) -/

section Parabola

variable {F : Type*} [Field F]

/-- The parabola `q_b (j) = j ^ 2 / 2 + b * j` of the paper. -/
def parabola (b j : F) : F := j ^ 2 / 2 + b * j

theorem parabola_pair (h : (2 : F) ≠ 0) (b d i : F) :
    parabola b (-i) + parabola b (d - i) =
      (i - d / 2 - b) ^ 2 - (b ^ 2 - d ^ 2 / 4) := by
  have h4 : (4 : F) ≠ 0 := by
    convert mul_ne_zero h h using 1
    ring
  unfold parabola
  field_simp
  ring

theorem parabola_triple (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (r i : F) :
    parabola 0 (-i) + parabola 0 (1 - i) + parabola 0 (r - i) =
      3 / 2 * ((i - (1 + r) / 3) ^ 2 + 2 / 9 * (r ^ 2 - r + 1)) := by
  have h9 : (9 : F) ≠ 0 := by
    convert mul_ne_zero h3 h3 using 1
    ring
  unfold parabola
  field_simp
  ring

end Parabola

/-- `quadFun` is `mu` times the parabola `q_b` with `b = lam / mu - 1 / 2`. -/
theorem quadFun_eq_parabola (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (lam mu : ZMod p)
    (hmu : mu ≠ 0) (j : ZMod p) :
    quadFun p lam mu j = mu * parabola (lam / mu - 1 / 2) j := by
  have h2 : (2 : ZMod p) ≠ 0 := sw_two_ne_zero p hp2
  unfold quadFun parabola
  field_simp
  ring

/-- The sum of `f` over a full period: `mu` for `p = 3`, and `0` for `p ≥ 5`. -/
theorem sum_quadFun_sub (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (lam mu i : ZMod p) :
    ∑ j : ZMod p, quadFun p lam mu (j - i) = if p = 3 then mu else 0 := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := sw_two_ne_zero p hp2
  have hshift : ∑ j : ZMod p, quadFun p lam mu (j - i) = ∑ j : ZMod p, quadFun p lam mu j :=
    Equiv.sum_comp (Equiv.subRight i) _
  have hq : ∀ j : ZMod p, quadFun p lam mu j = (lam - mu / 2) * j ^ 1 + mu / 2 * j ^ 2 := by
    intro j
    rw [quadFun]
    field_simp
    ring
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hp3' : 3 ≤ p := by
    have := hp.two_le
    omega
  have hS1 : ∑ j : ZMod p, j ^ 1 = 0 :=
    FiniteField.sum_pow_lt_card_sub_one _ 1 (by rw [hcard]; omega)
  rw [hshift]
  simp only [hq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS1, mul_zero, zero_add]
  by_cases hp3 : p = 3
  · subst hp3
    have hS2 : ∑ j : ZMod 3, j ^ 2 = 2 := sw_sum_sq_three
    rw [hS2, div_mul_cancel₀ _ h2]
    simp
  · have hp5 : 5 ≤ p := sw_five_le hp hp2 hp3
    have hS2 : ∑ j : ZMod p, j ^ 2 = 0 :=
      FiniteField.sum_pow_lt_card_sub_one _ 2 (by rw [hcard]; omega)
    rw [hS2, mul_zero]
    simp [hp3]

/-- The drift of constant signs. -/
theorem drift_const (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) (τ : ZMod p) (σ : ℤˣ)
    (i : ZMod p) : drift p f τ (fun _ => σ) i = τ + ((σ : ℤˣ) : ℤ) • ∑ j : ZMod p, f (j - i) := by
  rw [drift, Finset.smul_sum]

/-- The drift of all-positive signs with the signs at a finite set `A` of phases flipped. -/
theorem drift_flip (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) (τ : ZMod p)
    (A : Finset (ZMod p)) (i : ZMod p) :
    drift p f τ (fun j => if j ∈ A then -1 else 1) i =
      τ + ∑ j : ZMod p, f (j - i) - 2 * ∑ j ∈ A, f (j - i) := by
  have h : ∑ j : ZMod p, (((if j ∈ A then -1 else 1 : ℤˣ) : ℤˣ) : ℤ) • f (j - i) =
      ∑ j : ZMod p, (f (j - i) - 2 * if j ∈ A then f (j - i) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp
      ring
    · simp
  rw [drift, h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
    add_sub_assoc]

/-- Conic count (paper, Lemma 4.3): for `b ≠ 0` and `p ≥ 5` some `d ≠ 0` has `b² - d² / 4` a
nonsquare. -/
theorem exists_pair_nonsquare (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (b : ZMod p) (hb : b ≠ 0) :
    ∃ d : ZMod p, d ≠ 0 ∧ ¬ IsSquare (b ^ 2 - d ^ 2 / 4) := by
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast sw_natCast_ne_zero p 2 (by norm_num) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast sw_natCast_ne_zero p 3 (by norm_num) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := by exact_mod_cast sw_natCast_ne_zero p 4 (by norm_num) (by omega)
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    omega)
  -- a nonsquare `x ≠ -1`; then `d = 2 b (1 - x) / (1 + x)` gives `x (2 b / (1 + x))²`
  obtain ⟨x, hx, hx1⟩ : ∃ x : ZMod p, ¬ IsSquare x ∧ 1 + x ≠ 0 := by
    by_cases h : 1 + n = 0
    · refine ⟨4 * n, fun ⟨s, hs⟩ => hn ⟨s / 2, ?_⟩, fun h' => h3 ?_⟩
      · field_simp
        linear_combination hs
      · linear_combination 4 * h - h'
    · exact ⟨n, hn, h⟩
  have ht : 2 * b / (1 + x) ≠ 0 := div_ne_zero (mul_ne_zero h2 hb) hx1
  have key : ¬ IsSquare (b ^ 2 - (2 * b * ((1 - x) / (1 + x))) ^ 2 / 4) := by
    rintro ⟨s, hs⟩
    refine hx (sw_isSquare_of_mul_sq ht (s := s) ?_)
    rw [← hs]
    field_simp
    ring
  refine ⟨2 * b * ((1 - x) / (1 + x)), fun hd => key ⟨b, ?_⟩, key⟩
  rw [hd]
  ring

/-- Conic count (paper, Lemma 4.3): for `p ≥ 11` some `r ∉ {0, 1}` has
`-(2 / 9) (r² - r + 1)` a nonsquare. -/
theorem exists_triple_nonsquare (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ r : ZMod p, r ≠ 0 ∧ r ≠ 1 ∧ ¬ IsSquare (-(2 / 9 : ZMod p) * (r ^ 2 - r + 1)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast sw_natCast_ne_zero p 2 (by norm_num) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast sw_natCast_ne_zero p 3 (by norm_num) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast sw_natCast_ne_zero p 5 (by norm_num) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by exact_mod_cast sw_natCast_ne_zero p 6 (by norm_num) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by exact_mod_cast sw_natCast_ne_zero p 7 (by norm_num) (by omega)
  have h8 : (8 : ZMod p) ≠ 0 := by exact_mod_cast sw_natCast_ne_zero p 8 (by norm_num) (by omega)
  have h9 : (9 : ZMod p) ≠ 0 := by exact_mod_cast sw_natCast_ne_zero p 9 (by norm_num) (by omega)
  have h15 : (15 : ZMod p) ≠ 0 := by
    have h := mul_ne_zero h3 h5
    norm_num at h
    exact h
  by_cases hm2 : IsSquare (-2 : ZMod p)
  · -- `-2 = m²`: with `r = (u + 1) / 2` the value is `(m / 6)² (u² + 3)`
    obtain ⟨m, hm⟩ := hm2
    have hm0 : m ≠ 0 := by
      rintro rfl
      apply h2
      linear_combination -hm
    obtain ⟨u, hu⟩ : ∃ u : ZMod p, ¬ IsSquare (u ^ 2 + 3) := by
      by_contra hall
      push Not at hall
      obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
        rw [ZMod.ringChar_zmod_n]
        omega)
      have hk : ∀ k : ℕ, IsSquare ((k : ZMod p) * 3) := by
        intro k
        induction k with
        | zero => exact ⟨0, by simp⟩
        | succ k ih =>
          obtain ⟨s, hs⟩ := ih
          have h := hall s
          have e : s ^ 2 + 3 = ((k + 1 : ℕ) : ZMod p) * 3 := by
            push_cast
            linear_combination -hs
          rwa [e] at h
      apply hn
      have h := hk (n / 3).val
      rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ h3] at h
    have ht : m / 6 ≠ 0 := div_ne_zero hm0 h6
    have key : ¬ IsSquare (-(2 / 9 : ZMod p) * (((u + 1) / 2) ^ 2 - (u + 1) / 2 + 1)) := by
      rintro ⟨s, hs⟩
      refine hu (sw_isSquare_of_mul_sq ht (s := s) ?_)
      rw [← hs]
      field_simp
      linear_combination (-18 * (u ^ 2 + 3)) * hm
    have hsq : m / 3 * (m / 3) = -(2 / 9 : ZMod p) := by
      rw [div_mul_div_comm, ← hm]
      ring
    refine ⟨(u + 1) / 2, fun h0 => key ⟨m / 3, ?_⟩, fun h1 => key ⟨m / 3, ?_⟩, key⟩
    · rw [h0, hsq]
      ring
    · rw [h1, hsq]
      ring
  · -- `-2` is not a square: `r = 8 / 5` gives `-2 (7 / 15)²`
    refine ⟨8 / 5, div_ne_zero h8 h5, fun h => h3 ?_, ?_⟩
    · have h' : (8 : ZMod p) = 5 := (div_eq_one_iff_eq h5).mp h
      linear_combination h'
    · rintro ⟨s, hs⟩
      have ht : (7 / 15 : ZMod p) ≠ 0 := div_ne_zero h7 h15
      refine hm2 (sw_isSquare_of_mul_sq ht (s := s) ?_)
      rw [← hs]
      field_simp
      ring

/-- `-1 / 4` is a nonsquare modulo `7` (the case `p = 7`, `b = 0`: flip distance `d = 1`). -/
theorem not_isSquare_seven : ¬ IsSquare (-(4 : ZMod 7)⁻¹) := by
  have h : (4 : ZMod 7)⁻¹ = 2 := by
    have h42 : (4 : ZMod 7) * 2 = 1 := by decide
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact inv_eq_of_mul_eq_one_right h42
  rw [h]
  rintro ⟨s, hs⟩
  revert s
  decide

theorem prime_five_le {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : 5 ≤ p := by
  by_contra h
  have h4 : p ≤ 4 := by omega
  have h1 := hp.two_le
  interval_cases p
  · exact h2 rfl
  · exact h3 rfl
  · exact absurd hp (by norm_num)

theorem prime_eleven_le {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h5' : p ≠ 5) (h7 : p ≠ 7) :
    11 ≤ p := by
  by_contra h
  have h10 : p ≤ 10 := by omega
  interval_cases p
  · exact h5' rfl
  · exact absurd hp (by norm_num)
  · exact h7 rfl
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem zmod_two_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hpp : p.Prime := Fact.out
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := hpp.two_le
  omega

theorem zmod_three_ne_zero (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

/-- Signs from a pair flip (paper, Lemma 4.3, case `b ≠ 0` and the case `p = 7`): flipping the
phases `0` and `d` gives drift `-2 mu ((i - d / 2 - b)² - (b² - d² / 4))`. -/
theorem exists_signs_of_pair_nonsquare (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (lam mu : ZMod p)
    (hmu : mu ≠ 0) (d : ZMod p) (hd : d ≠ 0)
    (hns : ¬ IsSquare ((lam / mu - 1 / 2) ^ 2 - d ^ 2 / 4)) :
    ∃ ε : ZMod p → ℤˣ, ∀ i, drift p (quadFun p lam mu) 0 ε i ≠ 0 := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero p hp2
  refine ⟨fun j => if j ∈ ({0, d} : Finset (ZMod p)) then -1 else 1, fun i hi => hns ?_⟩
  rw [drift_flip, sum_quadFun_sub p hp2, ite_eq_right hp3, Finset.sum_pair hd.symm,
    quadFun_eq_parabola p hp2 lam mu hmu, quadFun_eq_parabola p hp2 lam mu hmu, ← mul_add,
    zero_sub, parabola_pair h2] at hi
  have h1 : 2 * (mu * ((i - d / 2 - (lam / mu - 1 / 2)) ^ 2 -
      ((lam / mu - 1 / 2) ^ 2 - d ^ 2 / 4))) = 0 := by linear_combination -hi
  have h3 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2)).resolve_left hmu
  exact ⟨i - d / 2 - (lam / mu - 1 / 2), by linear_combination -h3⟩

/-- Signs from a triple flip (paper, Lemma 4.3, case `b = 0`, `p ≥ 11`): flipping the phases
`0, 1, r` gives drift `-3 mu ((i - (1 + r) / 3)² + (2 / 9) (r² - r + 1))`. -/
theorem exists_signs_of_triple_nonsquare (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (lam mu : ZMod p)
    (hmu : mu ≠ 0) (hb : lam / mu - 1 / 2 = 0) (r : ZMod p) (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hns : ¬ IsSquare (-(2 / 9 : ZMod p) * (r ^ 2 - r + 1))) :
    ∃ ε : ZMod p → ℤˣ, ∀ i, drift p (quadFun p lam mu) 0 ε i ≠ 0 := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero p hp2
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero p hp
  refine ⟨fun j => if j ∈ ({0, 1, r} : Finset (ZMod p)) then -1 else 1, fun i hi => hns ?_⟩
  have h01 : (0 : ZMod p) ∉ ({1, r} : Finset (ZMod p)) := by
    simp [hr0.symm]
  have h1r : (1 : ZMod p) ∉ ({r} : Finset (ZMod p)) := by
    simp [hr1.symm]
  rw [drift_flip, sum_quadFun_sub p hp2, ite_eq_right hp3, Finset.sum_insert h01,
    Finset.sum_insert h1r, Finset.sum_singleton,
    quadFun_eq_parabola p hp2 lam mu hmu, quadFun_eq_parabola p hp2 lam mu hmu,
    quadFun_eq_parabola p hp2 lam mu hmu, hb, ← mul_add, ← mul_add, zero_sub, ← add_assoc,
    parabola_triple h2 h3] at hi
  have h1 : 2 * (mu * (3 / 2 * ((i - (1 + r) / 3) ^ 2 + 2 / 9 * (r ^ 2 - r + 1)))) = 0 := by
    linear_combination -hi
  have h4 := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2)).resolve_left
    hmu)).resolve_left (div_ne_zero h3 h2)
  exact ⟨i - (1 + r) / 3, by linear_combination -h4⟩

/-- **Quadratic signs** (paper, Lemma 4.3), together with the linear case `τ ≠ 0` of
Proposition 4.4. -/
theorem exists_signs_drift_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (lam mu τ : ZMod p)
    (h0 : mu ≠ 0 ∨ τ ≠ 0) (hex : ¬ (p = 5 ∧ τ = 0 ∧ 2 * lam = mu)) :
    ∃ ε : ZMod p → ℤˣ, ∀ i, drift p (quadFun p lam mu) τ ε i ≠ 0 := by
  have hpp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero p hp2
  by_cases hp3 : p = 3
  · by_cases hplus : τ + mu = 0
    · refine ⟨fun _ => -1, fun i hi => ?_⟩
      rw [drift_const, sum_quadFun_sub p hp2, ite_eq_left hp3, Units.val_neg, Units.val_one, neg_smul,
        one_smul] at hi
      have hmu2 : 2 * mu = 0 := by linear_combination hplus - hi
      have hmu : mu = 0 := (mul_eq_zero.mp hmu2).resolve_left h2
      have hτ : τ = 0 := by rwa [hmu, add_zero] at hplus
      exact h0.elim (fun h => h hmu) fun h => h hτ
    · refine ⟨fun _ => 1, fun i hi => hplus ?_⟩
      rwa [drift_const, sum_quadFun_sub p hp2, ite_eq_left hp3, Units.val_one, one_smul] at hi
  · have hp5 : 5 ≤ p := prime_five_le hpp hp2 hp3
    by_cases hτ : τ = 0
    · subst hτ
      have hmu : mu ≠ 0 := h0.resolve_right fun h => h rfl
      by_cases hb : lam / mu - 1 / 2 = 0
      · have h2lam : 2 * lam = mu := by
          have := (div_eq_div_iff hmu h2).mp (sub_eq_zero.mp hb)
          linear_combination this
        have hp5' : p ≠ 5 := fun h => hex ⟨h, rfl, h2lam⟩
        by_cases hp7 : p = 7
        · subst hp7
          refine exists_signs_of_pair_nonsquare 7 hp5 lam mu hmu 1 one_ne_zero ?_
          rw [hb, zero_pow two_ne_zero, one_pow, zero_sub, one_div]
          exact not_isSquare_seven
        · obtain ⟨r, hr0, hr1, hns⟩ :=
            exists_triple_nonsquare p (prime_eleven_le hpp hp5 hp5' hp7)
          exact exists_signs_of_triple_nonsquare p hp5 lam mu hmu hb r hr0 hr1 hns
      · obtain ⟨d, hd, hns⟩ := exists_pair_nonsquare p hp5 _ hb
        exact exists_signs_of_pair_nonsquare p hp5 lam mu hmu d hd hns
    · refine ⟨fun _ => 1, fun i hi => hτ ?_⟩
      rwa [drift_const, sum_quadFun_sub p hp2, ite_eq_right hp3, Units.val_one, one_smul, add_zero] at hi

/-- **Sweep words** (paper, Proposition 4.4, all cases): if `f = quadFun p lam mu` is not
identically zero, some signed word of length `p ^ 2 - 1` has `p ^ 2` prefixes with pairwise
distinct labels. -/
theorem exists_sweep_word (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (lam mu τ : ZMod p)
    (hf : lam ≠ 0 ∨ mu ≠ 0) :
    ∃ ws : List (ℤˣ × ℤˣ), ws.length + 1 = p ^ 2 ∧
      (ws.inits.map (sweepLabel p (quadFun p lam mu) τ)).Nodup := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  by_cases h0 : mu = 0 ∧ τ = 0
  · obtain ⟨rfl, rfl⟩ := h0
    exact ⟨linearWord p, length_linearWord p hp,
      linearWord_labels_nodup p hp2 lam (hf.resolve_right (by simp))⟩
  by_cases hex : p = 5 ∧ τ = 0 ∧ 2 * lam = mu
  · obtain ⟨rfl, rfl, h2⟩ := hex
    have hmu : mu ≠ 0 := fun h => h0 ⟨h, rfl⟩
    exact ⟨exceptionalWord, by decide, exceptionalWord_labels_nodup lam mu hmu h2⟩
  · have h0' : mu ≠ 0 ∨ τ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 hcon
    obtain ⟨ε, hε⟩ := exists_signs_drift_ne_zero p hp2 lam mu τ h0' hex
    exact ⟨signWord p ε, length_signWord p hp ε, signWord_labels_nodup p _ τ ε hε⟩

end FairTraversal
