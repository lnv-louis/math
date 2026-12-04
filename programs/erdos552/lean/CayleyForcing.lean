-- Referee lemmas for cayley_forcing.md and vt_nonsolvable.md. Written on Lean 4.19.0 by the
-- non-author referee; ported to Lean 4.33.1 / Mathlib 0df444a (the native evaluator step became decide +kernel).
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CayleyForcing

def parameter (j : ℕ) : ℕ := 740 + 1764 * j

def halfOrder (j : ℕ) : ℕ := 1555848 * j^2 + 1306242 * j + 274171

theorem order_eq (j : ℕ) :
    parameter j ^ 2 + parameter j + 2 = 2 * halfOrder j := by
  unfold parameter halfOrder
  ring

theorem progression_residues (j : ℕ) :
    parameter j % 4 = 0 ∧ (parameter j + 1) % 9 = 3 ∧
      (parameter j + 2) % 49 = 7 := by
  unfold parameter
  omega

theorem square_residue_obstructions :
    (∀ a b : Fin 9, (a.val ^ 2 + b.val ^ 2) % 9 ≠ 3) ∧
    (∀ a b : Fin 49, (a.val ^ 2 + b.val ^ 2) % 49 ≠ 7) := by
  decide +kernel

theorem discriminant : (1306242 : ℤ)^2 - 4 * 1555848 * 274171 = -7 * 882^2 := by
  norm_num

theorem pell_identity (q r t : ℤ) (h : q^2 + q + 2 = 2 * r * (t*r + 1)) :
    (4*t*r+2)^2 - 2*t*(2*q+1)^2 = 14*t+4 := by
  calc
    _ = 14*t+4 - 8*t*(q^2+q+2 - 2*r*(t*r+1)) := by ring
    _ = _ := by rw [h, sub_self, mul_zero, sub_zero]

theorem packing_excess (q b : ℤ) :
    b * ((q-3)^2 - (b-1)*(q-3)) - (b-1)*(q^2+q+2-b) =
      q * (q + 10 - (b+3)^2) + 4*b^2 + 3*b + 2 := by
  ring

theorem small_quotient_excluded (q b : ℤ) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (h : (b+3)^2 ≤ q+10) :
    (b-1)*(q^2+q+2-b) < b*((q-3)^2 - (b-1)*(q-3)) := by
  have hp := mul_nonneg hq (sub_nonneg.mpr h)
  have he := packing_excess q b
  nlinarith [sq_nonneg b]

theorem two_fibre_excluded (q b : ℤ) (hq : 16 ≤ q) (hb : q-3 ≤ b) :
    q^2 + q < 2*b*(b-1) := by
  have h₁ : 0 ≤ (b-(q-3))*(b+q-4) := mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ q*(q-15) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem large_prime_of_small_quotient (q r p : ℤ)
    (hq : 740 ≤ q) (hr : 0 < r) (hp : q^2 + q + 2 = 2*r*p)
    (h : (2*r+3)^2 ≤ q+10) : q+3 < p := by
  by_contra! hl
  have hr' : 1 ≤ r := by omega
  have hrq : 2*r ≤ q-2 := by
    nlinarith [sq_nonneg (2*r), show 0 ≤ r-1 by omega]
  have h₁ := mul_nonneg (show 0 ≤ 2*r by omega) (sub_nonneg.mpr hl)
  have h₂ := mul_nonneg (show 0 ≤ q+3 by omega) (sub_nonneg.mpr hrq)
  nlinarith

section Codegree

variable {V : Type*} (adj : V → V → Prop)

def CodegreeOne : Prop :=
  ∀ ⦃u v a b : V⦄, u ≠ v →
    adj u a → adj v a → adj u b → adj v b → a = b

theorem no_complete_bipartite_pair (h : CodegreeOne adj)
    {u v a b : V} (huv : u ≠ v) (hab : a ≠ b)
    (hua : adj u a) (hva : adj v a) (hub : adj u b) (hvb : adj v b) : False :=
  hab (h huv hua hva hub hvb)

theorem quotient_codegree_le {I : Type*} [DecidableEq I] [DecidableEq V]
    (h : CodegreeOne adj) (hsym : ∀ ⦃a b⦄, adj a b → adj b a)
    (fiber : V → I) (u : V) (J : Finset I) (T : Finset V)
    (mid endpoint : I → V)
    (hm : ∀ i ∈ J, fiber (mid i) = i)
    (ht : ∀ i ∈ J, endpoint i ∈ T)
    (hn : ∀ i ∈ J, endpoint i ≠ u)
    (hpath : ∀ i ∈ J, adj u (mid i) ∧ adj (mid i) (endpoint i)) :
    J.card ≤ T.card := by
  refine Finset.card_le_card_of_injOn endpoint ht ?_
  intro a ha b hb hab
  have hap := hpath a ha
  have hbp := hpath b hb
  have he : mid a = mid b :=
    h (Ne.symm (hn a ha)) hap.1 (hsym hap.2) hbp.1 (hab ▸ hsym hbp.2)
  rw [← hm a ha, ← hm b hb, he]

end Codegree

section Cayley

variable {G : Type*} [Group G] [DecidableEq G]

def cayleyAdj (S : Finset G) (x y : G) : Prop := x⁻¹ * y ∈ S

theorem cayley_outside_packing (S B H : Finset G)
    (h : CodegreeOne (cayleyAdj S)) (hBS : B ⊆ S)
    (hH : ∀ x ∈ B, ∀ y ∈ B, x*y⁻¹ ∈ H) :
    B.card * B.card - B.card ≤ (H.erase 1).card := by
  rw [← Finset.offDiag_card]
  refine Finset.card_le_card_of_injOn (fun z : G × G => z.1*z.2⁻¹) ?_ ?_
  · intro z hz
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hz
    exact Finset.mem_erase.mpr ⟨(not_congr mul_inv_eq_one).mpr hne, hH _ hx _ hy⟩
  · intro u hu v hv huv
    change u.1 * u.2⁻¹ = v.1 * v.2⁻¹ at huv
    obtain ⟨hu₁, hu₂, hune⟩ := Finset.mem_offDiag.mp hu
    obtain ⟨hv₁, hv₂, _⟩ := Finset.mem_offDiag.mp hv
    have huq : u.1*u.2⁻¹ ≠ 1 := (not_congr mul_inv_eq_one).mpr hune
    have e₁ : u.1 = v.1 := by
      apply h (Ne.symm huq)
      · simpa [cayleyAdj] using hBS hu₁
      · simpa [cayleyAdj, mul_assoc] using hBS hu₂
      · simpa [cayleyAdj] using hBS hv₁
      · rw [huv]
        simpa [cayleyAdj, mul_assoc] using hBS hv₂
    have e₂ : u.2 = v.2 := by
      rw [e₁, mul_right_inj] at huv
      simpa using huv
    exact Prod.ext e₁ e₂

end Cayley

section VTNonsolvable

open scoped BigOperators

theorem odd_cover_parallelogram {V : Type*} [Fintype V]
    (hodd : Odd (Fintype.card V)) (shift₁ shift₂ : Equiv.Perm V) (a b : V → ZMod 2) :
    ∃ x, a x + b (shift₁ x) + a (shift₂ x) + b x = 0 := by
  have hcard : (Fintype.card V : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk]
    push_cast
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp [htwo]
  have hdbl : ∀ z : ZMod 2, z + z = 0 := by decide
  have hne : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  by_contra! h
  have hs : (∑ x, (a x + b (shift₁ x) + a (shift₂ x) + b x)) = 1 := by
    simp [fun x => hne _ (h x), hcard]
  have hsa : (∑ x, a (shift₂ x)) = ∑ x, a x := Equiv.sum_comp shift₂ a
  have hsb : (∑ x, b (shift₁ x)) = ∑ x, b x := Equiv.sum_comp shift₁ b
  simp only [Finset.sum_add_distrib, hsa, hsb] at hs
  have hz (x y : ZMod 2) : x + y + x + y = 0 := by
    calc
      _ = (x + x) + (y + y) := by ac_rfl
      _ = 0 := by simp [hdbl]
  rw [hz] at hs
  exact zero_ne_one hs

theorem signed_resonance_identity (q r t s : ℤ)
    (h : q^2 + q + 2 = 2 * r * (t*r + s)) (hs : s^2 = 1) :
    (4*t*r+2*s)^2 - 2*t*(2*q+1)^2 = 14*t+4 := by
  calc
    _ = 14*t+4*s^2 - 8*t*(q^2+q+2 - 2*r*(t*r+s)) := by ring
    _ = _ := by rw [hs, h, sub_self, mul_zero, sub_zero, mul_one]

theorem triangular_degree_identity (q a : ℤ)
    (h : 2*(q^2+q+2) = a*(a+1)) :
    (2*a+1)^2 - 2*(2*q+1)^2 = 15 := by
  calc
    _ = 15 + 4 * (a*(a+1) - 2*(q^2+q+2)) := by ring
    _ = _ := by rw [h, sub_self, mul_zero, add_zero]

theorem rank_three_order_excluded (q k lam : ℤ)
    (hq : 1 ≤ q) (hk : 0 ≤ k) (hl : lam = 0 ∨ lam = 1) :
    q^2+q+2 ≠ k^2-k*lam+1 := by
  intro h
  rcases hl with rfl | rfl
  · by_cases hqk : k ≤ q
    · have hp := mul_nonneg (sub_nonneg.mpr hqk) (show 0 ≤ q+k by omega)
      nlinarith
    · have hp := mul_nonneg (show 0 ≤ k-(q+1) by omega)
        (show 0 ≤ k+q+1 by omega)
      nlinarith
  · have hpar (x : ℤ) : (x^2 + x) % 2 = 0 := by
      have he : (x^2+x)%2 = ((x%2)^2+x%2)%2 := by
        simp only [pow_two]
        calc
          (x*x+x)%2 = ((x*x)%2 + x%2)%2 := Int.add_emod _ _ _
          _ = (((x%2)*(x%2))%2 + x%2)%2 := by rw [Int.mul_emod x x]
          _ = ((x%2)*(x%2) + x%2)%2 := by
            simpa only [Int.emod_emod] using
              (Int.add_emod ((x%2)*(x%2)) (x%2) 2).symm
      rw [he]
      have hr : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hr with hr | hr <;> norm_num [hr]
    have h' : q^2 + q + 2 = (k-1)^2 + (k-1) + 1 := by nlinarith
    have hqmod := hpar q
    have hkmod := hpar (k-1)
    omega

theorem two_point_blocks_excluded (q k : ℤ) (hq : 5 ≤ q) (hk : k ≤ q+1) :
    4*k < q^2+q := by
  have h := mul_nonneg (show 0 ≤ q-5 by omega) (show 0 ≤ q+1 by omega)
  nlinarith

theorem sparse_orbit_inequality (q s l : ℤ) :
    (q-3)^2*l ≤ (q^2+q+1+s-l)*(l+q+2) ↔
      l^2 ≤ (6*q+s-10)*l+(q+2)*(q^2+q+1+s) := by
  constructor <;> intro h <;> nlinarith

end VTNonsolvable

end CayleyForcing
