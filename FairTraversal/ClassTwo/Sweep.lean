module

public import FairTraversal.Paths

/-!
# Sweeping a finite abelian quotient with two commuting translations

The combinatorial core of the cyclic-defect lift (paper, Lemma 3.3), stated without coordinates:
if `x` and `y` commute, the word `(x ^ (m - 1) y) ^ (b - 1) x ^ (m - 1)` has partial products in
pairwise distinct left cosets of `H`, where `m` is the order of `x` modulo `H` and
`m * b = [⟨x, y⟩ : ⟨x, y⟩ ⊓ H]`. In the paper `x` and `y` are the translations `X = (1, 0)` and
`Y = (-1, -u)` of the group `𝒦`.
-/

@[expose] public section

namespace FairTraversal

variable {G : Type*} [Group G]

/-- `b` rounds of `m - 1` positive signs, separated by single negative signs. -/
def sweepWord (m b : ℕ) : List ℤˣ :=
  (List.replicate (b - 1) (List.replicate (m - 1) (1 : ℤˣ) ++ [-1])).flatten ++
    List.replicate (m - 1) 1

theorem sweepWord_one (m : ℕ) : sweepWord m 1 = List.replicate (m - 1) 1 := by
  simp [sweepWord]

theorem sweepWord_add_two (m b : ℕ) :
    sweepWord m (b + 2) = List.replicate (m - 1) 1 ++ (-1) :: sweepWord m (b + 1) := by
  simp [sweepWord, List.replicate_succ]

theorem length_sweepWord {m b : ℕ} (hm : 0 < m) (hb : 0 < b) :
    (sweepWord m b).length + 1 = m * b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  induction c with
  | zero => rw [sweepWord_one, List.length_replicate]; omega
  | succ c ih =>
    have ih' := ih (by omega)
    have h2 : m * (c + 1 + 1) = m * (c + 1) + m := by ring
    rw [sweepWord_add_two, List.length_append, List.length_cons, List.length_replicate, h2]
    omega

/-- The sum of the signs is `b (m - 1) - (b - 1)`. -/
theorem sum_sweepWord {m b : ℕ} (hm : 0 < m) (hb : 0 < b) :
    ((sweepWord m b).map fun η : ℤˣ => (η : ℤ)).sum = (b : ℤ) * ((m : ℤ) - 1) - ((b : ℤ) - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hrep : ((List.replicate (m - 1) (1 : ℤˣ)).map fun η : ℤˣ => (η : ℤ)).sum = (m : ℤ) - 1 := by
    simp [Nat.cast_sub hm]
  induction c with
  | zero => rw [sweepWord_one, hrep]; simp
  | succ c ih =>
    have ih' := ih (by omega)
    rw [sweepWord_add_two, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hrep, ih']
    push_cast
    ring

/-- The sign sum is prime to `p` when `p ∣ m` and `b` is `1` or a multiple of `p`
(paper, Lemma 3.3: the final exponent is `-1` or `1` modulo `p`). -/
theorem not_dvd_sum_sweepWord {p m b : ℕ} (hp : p.Prime) (hm : 0 < m) (hb : 0 < b) (hpm : p ∣ m)
    (hpb : b = 1 ∨ p ∣ b) :
    ¬ (p : ℤ) ∣ ((sweepWord m b).map fun η : ℤˣ => (η : ℤ)).sum := by
  rw [sum_sweepWord hm hb]
  intro h
  have hpm' : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
  have h1 : (p : ℤ) ∣ 1 := by
    rcases hpb with rfl | hpb
    · have := dvd_sub hpm' h
      simpa using this
    · have hpb' : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hpb
      have := dvd_sub (dvd_add h hpb') (dvd_mul_of_dvd_left hpb' ((m : ℤ) - 1))
      have e : (b : ℤ) * ((m : ℤ) - 1) - ((b : ℤ) - 1) + b - b * ((m : ℤ) - 1) = 1 := by ring
      rwa [e] at this
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by exact_mod_cast h1))

theorem scanl_replicate_one_append {x y : G} (k : ℕ) (g : G) (l : List ℤˣ) :
    (List.replicate k (1 : ℤˣ) ++ l).scanl (fun g η => g * if η = 1 then x else y) g =
      (List.range k).map (fun n => g * x ^ n) ++
        l.scanl (fun g η => g * if η = 1 then x else y) (g * x ^ k) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.scanl_cons, ite_eq_left rfl, ih,
      List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    congr 1
    · simp
    · congr 1
      · refine List.map_congr_left fun n _ => ?_
        simp [pow_succ', mul_assoc]
      · rw [pow_succ', mul_assoc]

theorem scanl_sweepWord_aux {x y : G} (hxy : Commute x y) (m' c : ℕ) (g : G) :
    (sweepWord (m' + 1) (c + 1)).scanl (fun g η => g * if η = 1 then x else y) g =
      (List.range ((m' + 1) * (c + 1))).map fun n =>
        g * (x ^ (n % (m' + 1) + m' * (n / (m' + 1))) * y ^ (n / (m' + 1))) := by
  have hsmall : ∀ n < m' + 1, x ^ (n % (m' + 1) + m' * (n / (m' + 1))) * y ^ (n / (m' + 1)) =
      x ^ n := by
    intro n hn
    rw [Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
    simp
  induction c generalizing g with
  | zero =>
    rw [sweepWord_one, ← List.append_nil (List.replicate _ _), scanl_replicate_one_append,
      Nat.add_sub_cancel, Nat.zero_add, mul_one, List.range_succ, List.map_append]
    congr 1
    · refine List.map_congr_left fun n hn => ?_
      rw [hsmall n (by have := List.mem_range.mp hn; omega)]
    · rw [List.map_singleton, hsmall m' (by omega), List.scanl_nil]
  | succ c ih =>
    have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
    have h2 : (m' + 1) * (c + 1 + 1) = (m' + 1) + (m' + 1) * (c + 1) := by ring
    rw [sweepWord_add_two, scanl_replicate_one_append, Nat.add_sub_cancel, List.scanl_cons,
      ite_eq_right hne, ih, h2, List.range_add, List.map_append, List.range_succ, List.map_append,
      List.map_map, List.append_assoc]
    congr 1
    · refine List.map_congr_left fun n hn => ?_
      rw [hsmall n (by have := List.mem_range.mp hn; omega)]
    · congr 1
      · exact (congrArg (g * ·) (hsmall m' (by omega))).symm
      · refine List.map_congr_left fun n _ => ?_
        have hc : ∀ e : ℕ, y * x ^ e = x ^ e * y := fun e => ((hxy.pow_left e).eq).symm
        have e1 : (m' + 1 + n) % (m' + 1) = n % (m' + 1) := Nat.add_mod_left _ _
        have e2 : (m' + 1 + n) / (m' + 1) = n / (m' + 1) + 1 :=
          Nat.add_div_left _ (Nat.succ_pos m')
        have e3 : n % (m' + 1) + m' * (n / (m' + 1) + 1) =
            m' + (n % (m' + 1) + m' * (n / (m' + 1))) := by ring
        simp only [Function.comp_apply]
        rw [e1, e2, e3, pow_add x m', pow_succ' y]
        simp only [mul_assoc]
        rw [← mul_assoc y, hc, mul_assoc]

/-- The partial products of the sweep word: the `n`-th is `x ^ (n % m + (m - 1) * (n / m)) *
y ^ (n / m)`. -/
theorem scanl_sweepWord {x y : G} (hxy : Commute x y) {m b : ℕ} (hm : 0 < m) (hb : 0 < b) :
    (sweepWord m b).scanl (fun g η => g * if η = 1 then x else y) 1 =
      (List.range (m * b)).map fun n => x ^ (n % m + (m - 1) * (n / m)) * y ^ (n / m) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [scanl_sweepWord_aux hxy m' c 1]
  simp only [one_mul, Nat.add_sub_cancel]

/-- The sweep parameters in a finite commutative group generated by `x` and `y`: `m` is the order
of `x` modulo `N` and `b` the order of `y` modulo `N` and `x`. -/
theorem exists_sweep_parameters_comm {A : Type*} [CommGroup A] [Finite A] (N : Subgroup A)
    (x y : A) (hgen : Subgroup.closure {x, y} = ⊤) :
    ∃ m b : ℕ, 0 < m ∧ 0 < b ∧ m * b = N.index ∧
      (∀ k : ℕ, x ^ k ∈ N ↔ m ∣ k) ∧
      ∀ n < m * b, ∀ n' < m * b,
        (x ^ (n % m + (m - 1) * (n / m)) * y ^ (n / m))⁻¹ *
          (x ^ (n' % m + (m - 1) * (n' / m)) * y ^ (n' / m)) ∈ N → n = n' := by
  let Z : Subgroup (A ⧸ N) := Subgroup.zpowers (x : A ⧸ N)
  have hx1 : (((x : A ⧸ N)) : (A ⧸ N) ⧸ Z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  have hcard : orderOf (((y : A ⧸ N)) : (A ⧸ N) ⧸ Z) = Nat.card ((A ⧸ N) ⧸ Z) := by
    apply orderOf_eq_card_of_forall_mem_zpowers
    intro q
    obtain ⟨q1, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q1
    have ha : a ∈ Subgroup.closure {x, y} := hgen ▸ Subgroup.mem_top a
    obtain ⟨i, j, rfl⟩ := Subgroup.mem_closure_pair.mp ha
    refine Subgroup.mem_zpowers_iff.mpr ⟨j, ?_⟩
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow,
      QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, hx1, one_zpow, one_mul]
  have hm : 0 < orderOf (x : A ⧸ N) := orderOf_pos _
  refine ⟨orderOf (x : A ⧸ N), orderOf (((y : A ⧸ N)) : (A ⧸ N) ⧸ Z), hm, orderOf_pos _, ?_, ?_, ?_⟩
  · rw [hcard, ← Nat.card_zpowers]
    exact Subgroup.card_mul_index Z
  · intro k
    rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  · intro n hn n' hn' h
    have h1 := QuotientGroup.eq.mpr h
    have h2 := congrArg (QuotientGroup.mk : A ⧸ N → (A ⧸ N) ⧸ Z) h1
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow] at h1 h2
    rw [hx1] at h2
    simp only [one_pow, one_mul] at h2
    have hj : n / orderOf (x : A ⧸ N) = n' / orderOf (x : A ⧸ N) :=
      pow_injOn_Iio_orderOf (Nat.div_lt_of_lt_mul hn) (Nat.div_lt_of_lt_mul hn') h2
    rw [hj, mul_left_inj, pow_add, pow_add, mul_left_inj] at h1
    have hk : n % orderOf (x : A ⧸ N) = n' % orderOf (x : A ⧸ N) :=
      pow_injOn_Iio_orderOf (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h1
    rw [← Nat.div_add_mod n (orderOf (x : A ⧸ N)), ← Nat.div_add_mod n' (orderOf (x : A ⧸ N)),
      hj, hk]

/-- The counting behind the sweep: with `m` the order of `x` modulo `H` and
`m * b = [⟨x, y⟩ : ⟨x, y⟩ ⊓ H]`, the `m * b` elements `x ^ k * (x ^ (m - 1) * y) ^ j`
(`k < m`, `j < b`) lie in distinct left cosets of `H`. -/
theorem exists_sweep_parameters [Finite G] (H : Subgroup G) {x y : G} (hxy : Commute x y) :
    ∃ m b : ℕ, 0 < m ∧ 0 < b ∧ m * b = H.relIndex (Subgroup.closure {x, y}) ∧
      (∀ k : ℕ, x ^ k ∈ H ↔ m ∣ k) ∧
      ∀ n < m * b, ∀ n' < m * b,
        (x ^ (n % m + (m - 1) * (n / m)) * y ^ (n / m))⁻¹ *
          (x ^ (n' % m + (m - 1) * (n' / m)) * y ^ (n' / m)) ∈ H → n = n' := by
  have hcomm : ({x, y} : Set G).Pairwise Commute := by
    rintro a (rfl | rfl) b (rfl | rfl) -
    · exact Commute.refl _
    · exact hxy
    · exact hxy.symm
    · exact Commute.refl _
  have hC : IsMulCommutative (Subgroup.closure ({x, y} : Set G)) :=
    Subgroup.isMulCommutative_closure hcomm
  let _ : CommGroup (Subgroup.closure ({x, y} : Set G)) :=
    { (inferInstance : Group (Subgroup.closure ({x, y} : Set G))) with
      mul_comm := fun a b => mul_comm' a b }
  have hx : x ∈ Subgroup.closure ({x, y} : Set G) := Subgroup.subset_closure (by simp)
  have hy : y ∈ Subgroup.closure ({x, y} : Set G) := Subgroup.subset_closure (by simp)
  have hgen : Subgroup.closure
      ({⟨x, hx⟩, ⟨y, hy⟩} : Set (Subgroup.closure ({x, y} : Set G))) = ⊤ := by
    have := Subgroup.closure_closure_coe_preimage (k := ({x, y} : Set G))
    convert this using 2
    ext ⟨a, ha⟩
    simp [Subtype.ext_iff]
  obtain ⟨m, b, hm, hb, hmb, hpow, hinj⟩ := exists_sweep_parameters_comm
    (H.subgroupOf (Subgroup.closure ({x, y} : Set G))) ⟨x, hx⟩ ⟨y, hy⟩ hgen
  refine ⟨m, b, hm, hb, hmb, ?_, ?_⟩
  · intro k
    rw [← hpow k, Subgroup.mem_subgroupOf]
    rfl
  · intro n hn n' hn' h
    apply hinj n hn n' hn'
    rw [Subgroup.mem_subgroupOf]
    exact h

/-- **Two-translation sweep.** -/
theorem exists_sweep [Finite G] (H : Subgroup G) {x y : G} (hxy : Commute x y) :
    ∃ m b : ℕ, 0 < m ∧ 0 < b ∧ m * b = H.relIndex (Subgroup.closure {x, y}) ∧
      (∀ k : ℕ, x ^ k ∈ H ↔ m ∣ k) ∧
      ((sweepWord m b).scanl (fun g η => g * if η = 1 then x else y) 1).Pairwise
        fun g g' => g⁻¹ * g' ∉ H := by
  obtain ⟨m, b, hm, hb, hmb, hpow, hinj⟩ := exists_sweep_parameters H hxy
  refine ⟨m, b, hm, hb, hmb, hpow, ?_⟩
  rw [scanl_sweepWord hxy hm hb, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := m * b))
  intro n n' hn hn' hlt hmem
  exact absurd (hinj n (List.mem_range.mp hn) n' (List.mem_range.mp hn') hmem) hlt.ne

end FairTraversal
