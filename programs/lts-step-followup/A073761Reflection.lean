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

end A073761

#print axioms A073761.sub_mem_periodRemainders
#print axioms A073761.residueCount_reflection
#print axioms A073761.equi_iff_five_counts
