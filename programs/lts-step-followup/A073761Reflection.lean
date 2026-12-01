import A073761Residues

namespace A073761

noncomputable def periodRemainders (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (per p)).image fun k => 10 ^ k % p

noncomputable def residueCount (p a : ℕ) : ℕ :=
  ((periodRemainders p).filter fun h => h % 10 = a).card

private theorem ten_ne_zero (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10) :
    (10 : ZMod p) ≠ 0 := by
  intro h
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc
    ((ZMod.natCast_eq_zero_iff 10 p).1 (by exact_mod_cast h)))

private theorem per_pos (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10) :
    0 < per p := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : per p ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one (ten_ne_zero p hp hc)
  by_contra! h
  have hz : per p = 0 := by omega
  rw [hz, zero_dvd_iff] at hdiv
  have := hp.two_le
  omega

private theorem val_ten_pow (p k : ℕ) :
    ((10 : ZMod p) ^ k).val = 10 ^ k % p := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.val_natCast p (10 ^ k)

private theorem neg_one_eq_half_period (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10)
    (hd : 10 ∣ per p) : (10 : ZMod p) ^ (per p / 2) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos := per_pos p hp hc
  have hmul : per p / 2 * 2 = per p := by omega
  have hsq : ((10 : ZMod p) ^ (per p / 2)) ^ 2 = 1 := by
    rw [← pow_mul, hmul, per, pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hsq with he | he
  · have hdiv : per p ∣ per p / 2 := orderOf_dvd_of_pow_eq_one he
    have := Nat.le_of_dvd (by omega : 0 < per p / 2) hdiv
    omega
  · exact he

theorem periodRemainders_bounds (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10)
    {h : ℕ} (hh : h ∈ periodRemainders p) : 0 < h ∧ h < p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh
  have hne : (10 : ZMod p) ^ k ≠ 0 := pow_ne_zero _ (ten_ne_zero p hp hc)
  exact ⟨by rw [← val_ten_pow]; exact ZMod.val_pos.mpr hne, Nat.mod_lt _ hp.pos⟩

theorem sub_mem_periodRemainders (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10)
    (hd : 10 ∣ per p) {h : ℕ} (hh : h ∈ periodRemainders p) :
    p - h ∈ periodRemainders p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  let s := per p / 2
  have hs : (10 : ZMod p) ^ s = -1 := neg_one_eq_half_period p hp hc hd
  have hpos := per_pos p hp hc
  have hs' : s * 2 = per p := by dsimp [s]; omega
  let : NeZero ((10 : ZMod p) ^ k) := ⟨pow_ne_zero _ (ten_ne_zero p hp hc)⟩
  have hval (j : ℕ) (hj : (10 : ZMod p) ^ j = -((10 : ZMod p) ^ k)) :
      10 ^ j % p = p - 10 ^ k % p := by
    rw [← val_ten_pow, hj, ZMod.val_neg_of_ne_zero, val_ten_pow]
  by_cases hks : k ≤ s
  · exact Finset.mem_image.mpr ⟨k + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      hval _ (by rw [pow_add, hs, mul_neg_one])⟩
  · have hsum : k - s + s = k := by omega
    refine Finset.mem_image.mpr ⟨k - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hval _ ?_⟩
    conv_rhs => rw [← hsum, pow_add, hs, mul_neg_one, neg_neg]

theorem sub_mod_ten (p h : ℕ) (hp : p % 10 = 1) (hh : h ≤ p) :
    (p - h) % 10 = (11 - h % 10) % 10 := by
  omega

theorem residueCount_reflection (p a : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10)
    (hd : 10 ∣ per p) (ha : a < 10) :
    residueCount p a = residueCount p ((11 - a) % 10) := by
  have hmod := mod_ten_of_dvd_per p hp hc hd
  have hreflect {h : ℕ} (hh : h ∈ periodRemainders p) :
      p - h ∈ periodRemainders p ∧ (p - h) % 10 = (11 - h % 10) % 10 := by
    exact ⟨sub_mem_periodRemainders p hp hc hd hh,
      sub_mod_ten p h hmod (periodRemainders_bounds p hp hc hh).2.le⟩
  unfold residueCount
  refine Finset.card_bij (fun h _ => p - h) ?_ ?_ ?_
  · intro h hh
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨(hreflect hm).1, by rw [(hreflect hm).2, hr]⟩
  · intro h₁ hh₁ h₂ hh₂ he
    have h₁p := (periodRemainders_bounds p hp hc (Finset.mem_filter.mp hh₁).1).2
    have h₂p := (periodRemainders_bounds p hp hc (Finset.mem_filter.mp hh₂).1).2
    omega
  · intro h hh
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hh
    have hlt := (periodRemainders_bounds p hp hc hm).2
    have hres := (hreflect hm).2
    refine ⟨p - h, Finset.mem_filter.mpr ⟨(hreflect hm).1, ?_⟩, by omega⟩
    rw [hres, hr]
    omega

theorem equi_iff_residueCount (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10)
    (hd : 10 ∣ per p) :
    Equi p ↔ ∀ a : ℕ, a < 10 → 10 * residueCount p a = per p := by
  let : Fact p.Prime := ⟨hp⟩
  have hfin : IsOfFinOrder (10 : ZMod p) := orderOf_pos_iff.mp (per_pos p hp hc)
  have hcard (a : ℕ) : ((Finset.Icc 1 (per p)).filter
      fun k => 10 ^ k % p % 10 = a).card = residueCount p a := by
    unfold residueCount
    refine Finset.card_bij (fun k _ => 10 ^ k % p) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, hm, rfl⟩, hr⟩
    · intro j hj k hk he
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hpow : (10 : ZMod p) ^ j = (10 : ZMod p) ^ k := by
        apply ZMod.val_injective p
        simpa only [val_ten_pow] using he
      have heq : j % per p = k % per p := hfin.pow_inj_mod.mp hpow
      have hmod (n : ℕ) (hn : n ≤ per p) :
          n % per p = if n = per p then 0 else n := by
        split
        · simp_all only [Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hmod _ hj₂, hmod _ hk₂] at heq
      split at heq <;> split at heq <;> omega
    · intro h hh
      obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hh
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hr⟩, rfl⟩
  rw [equi_iff_rem p (mod_ten_of_dvd_per p hp hc hd)]
  simp only [hcard]

theorem equi_iff_five_counts (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10)
    (hd : 10 ∣ per p) :
    Equi p ↔
      let A := residueCount p 0
      let B := residueCount p 2
      let C := residueCount p 3
      let D := residueCount p 4
      let E := residueCount p 5
      (A + E = per p / 5 ∧ B + D = per p / 5 ∧ 2 * C = per p / 5) ∧ A = E ∧ B = D := by
  rw [equi_iff_residueCount p hp hc hd]
  dsimp only
  constructor
  · intro h
    have hA := h 0 (by decide)
    have hB := h 2 (by decide)
    have hC := h 3 (by decide)
    have hD := h 4 (by decide)
    have hE := h 5 (by decide)
    omega
  · rintro ⟨⟨hAE, hBD, hC⟩, he, hf⟩ a ha
    have h₀ : residueCount p 0 = residueCount p 1 :=
      residueCount_reflection p 0 hp hc hd (by decide)
    have h₂ : residueCount p 2 = residueCount p 9 :=
      residueCount_reflection p 2 hp hc hd (by decide)
    have h₃ : residueCount p 3 = residueCount p 8 :=
      residueCount_reflection p 3 hp hc hd (by decide)
    have h₄ : residueCount p 4 = residueCount p 7 :=
      residueCount_reflection p 4 hp hc hd (by decide)
    have h₅ : residueCount p 5 = residueCount p 6 :=
      residueCount_reflection p 5 hp hc hd (by decide)
    interval_cases a <;> omega

private theorem pow_mem_periodRemainders (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10)
    (k : ℕ) : 10 ^ k % p ∈ periodRemainders p := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos := per_pos p hp hc
  have hfin : IsOfFinOrder (10 : ZMod p) := orderOf_pos_iff.mp hpos
  let j := if k % per p = 0 then per p else k % per p
  have hj : 1 ≤ j ∧ j ≤ per p := by
    dsimp [j]
    split
    · omega
    · have := Nat.mod_lt k hpos
      omega
  have heq : (10 : ZMod p) ^ j = (10 : ZMod p) ^ k := by
    apply hfin.pow_inj_mod.mpr
    change j % per p = k % per p
    dsimp [j]
    split <;> simp_all only [Nat.mod_self, Nat.mod_mod]
  exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr hj, by rw [← val_ten_pow, heq, val_ten_pow]⟩

private theorem double_maps_periodRemainders (p : ℕ) (hp : p.Prime)
    (hc : Nat.Coprime p 10) (ht : ∃ k : ℕ, 10 ^ k % p = 2) :
    Set.MapsTo (fun r => 2 * r % p) (periodRemainders p) (periodRemainders p) := by
  rintro r hr
  obtain ⟨k, hk⟩ := ht
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
  change 2 * (10 ^ j % p) % p ∈ periodRemainders p
  rw [← hk, ← Nat.mul_mod, ← pow_add]
  exact pow_mem_periodRemainders p hp hc (k + j)

private theorem double_mod_of_le (p r : ℕ) (hr : r < p) (h : p ≤ 2 * r) :
    2 * r % p = 2 * r - p := by
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show 2 * r - p < p by omega)]

private theorem double_mod_inj (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10) :
    Set.InjOn (fun r => 2 * r % p) (periodRemainders p) := by
  intro r hr s hs heq
  change 2 * r % p = 2 * s % p at heq
  have hrp := (periodRemainders_bounds p hp hc hr).2
  have hsp := (periodRemainders_bounds p hp hc hs).2
  have hodd : p % 2 = 1 := by
    have hp2 : p ≠ 2 := by
      rintro rfl
      norm_num at hc
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    omega
  rcases lt_or_ge (2 * r) p with h | h <;> rcases lt_or_ge (2 * s) p with i | i
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt i] at heq
    omega
  · rw [Nat.mod_eq_of_lt h, double_mod_of_le p s hsp i] at heq
    omega
  · rw [double_mod_of_le p r hrp h, Nat.mod_eq_of_lt i] at heq
    omega
  · rw [double_mod_of_le p r hrp h, double_mod_of_le p s hsp i] at heq
    omega

private theorem double_mod_residue_iff (p r a : ℕ) (hp : p % 10 = 1) (hr : r < p)
    (ha : a < 5) :
    r % 5 = a ↔ 2 * r % p % 10 = 2 * a ∨ 2 * r % p % 10 = (2 * a + 9) % 10 := by
  rcases lt_or_ge (2 * r) p with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [double_mod_of_le p r hr h]
    omega

/-- With doubling closed on the period, there are two ways to group its residues modulo five. -/
theorem modFive_count_eq_double (p a : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10)
    (hd : 10 ∣ per p) (ht : ∃ k : ℕ, 10 ^ k % p = 2) (ha : a < 5) :
    residueCount p a + residueCount p (a + 5) =
      residueCount p (2 * a) + residueCount p ((2 * a + 9) % 10) := by
  have hbij := double_maps_periodRemainders p hp hc ht
  have hinj := double_mod_inj p hp hc
  have hsurj := Finset.surjOn_of_injOn_of_card_le _ hbij hinj le_rfl
  have hmod (r : ℕ) (hr : r ∈ periodRemainders p) :=
    double_mod_residue_iff p r a (mod_ten_of_dvd_per p hp hc hd)
      (periodRemainders_bounds p hp hc hr).2 ha
  have hsplit (b c : ℕ) (hne : b ≠ c) :
      ((periodRemainders p).filter fun r => r % 10 = b ∨ r % 10 = c).card =
        residueCount p b + residueCount p c := by
    have hdis : Disjoint ((periodRemainders p).filter fun r => r % 10 = b)
        ((periodRemainders p).filter fun r => r % 10 = c) := by
      apply Finset.disjoint_filter.mpr
      intro r _ hb hc'
      exact hne (hb.symm.trans hc')
    unfold residueCount
    rw [Finset.filter_or, Finset.card_union_of_disjoint hdis]
  rw [← hsplit a (a + 5) (by omega), ← hsplit (2 * a) ((2 * a + 9) % 10) (by omega)]
  refine Finset.card_bij (fun r _ => 2 * r % p) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hm, ha'⟩ := Finset.mem_filter.mp hr
    have : r % 5 = a := by omega
    exact Finset.mem_filter.mpr ⟨hbij hm, (hmod r hm).mp this⟩
  · intro r hr s hs heq
    exact hinj (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hs).1 heq
  · intro s hs
    obtain ⟨hm, ha'⟩ := Finset.mem_filter.mp hs
    obtain ⟨r, hr, rfl⟩ := hsurj hm
    have := (hmod r hr).mpr ha'
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, by omega⟩, rfl⟩

/-- If two is a power of ten modulo the prime, uniformity modulo five already suffices. -/
theorem equi_iff_modFive_of_two_mem (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime p 10)
    (hd : 10 ∣ per p) (ht : ∃ k : ℕ, 10 ^ k % p = 2) :
    Equi p ↔ ∀ a : ℕ, a < 5 → residueCount p a + residueCount p (a + 5) = per p / 5 := by
  constructor
  · intro he a ha
    have h := (equi_iff_residueCount p hp hc hd).mp he
    have h₁ := h a (by omega)
    have h₂ := h (a + 5) (by omega)
    omega
  · intro he
    have h₀ := he 0 (by decide)
    have h₂ := he 2 (by decide)
    have h₃ := he 3 (by decide)
    have hdouble₂ := modFive_count_eq_double p 2 hp hc hd ht (by decide)
    have hdouble₃ := modFive_count_eq_double p 3 hp hc hd ht (by decide)
    have href₃ := residueCount_reflection p 3 hp hc hd (by decide)
    have href₄ := residueCount_reflection p 4 hp hc hd (by decide)
    have href₅ := residueCount_reflection p 5 hp hc hd (by decide)
    change residueCount p 0 + residueCount p 5 = per p / 5 at h₀
    change residueCount p 2 + residueCount p 7 = per p / 5 at h₂
    change residueCount p 3 + residueCount p 8 = per p / 5 at h₃
    change residueCount p 3 = residueCount p 8 at href₃
    change residueCount p 4 = residueCount p 7 at href₄
    change residueCount p 5 = residueCount p 6 at href₅
    change residueCount p 2 + residueCount p 7 = residueCount p 4 + residueCount p 3 at hdouble₂
    change residueCount p 3 + residueCount p 8 = residueCount p 6 + residueCount p 5 at hdouble₃
    apply (equi_iff_five_counts p hp hc hd).mpr
    dsimp only
    exact ⟨⟨h₀, by omega, by omega⟩, by omega, by omega⟩

end A073761

#print axioms A073761.sub_mem_periodRemainders
#print axioms A073761.residueCount_reflection
#print axioms A073761.equi_iff_five_counts
#print axioms A073761.modFive_count_eq_double
#print axioms A073761.equi_iff_modFive_of_two_mem
