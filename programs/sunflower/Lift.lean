import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Finsupp
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Set-to-word lifting, Abbott–Hanson–Sauer substitution, and `D ≥ 4` for three petals

Any `k`-uniform `r`-sunflower-free set family `H` on `Fin v` lifts an `r`-free word family
of length `n - k` to an `r`-free word family of length `n` of size `H.card * W.card`
(for `v ≤ n`). Iterating this lift transfers set-space exponential lower bounds directly
to word space. Combined with the Abbott–Hanson–Sauer self-substitution of the ten-triple
projective-plane seed, this refutes `D = 3` (`4 ≤ D`) and proves that the real word-space
base for three petals is at least `√10`.
-/

namespace SunflowerLift

open Finset

/-- The sunflower-free condition of the Left to Solve word-space step `R1.H2`. -/
def WordFree (r n m : ℕ) (W : Finset (Fin n → Fin m)) : Prop :=
  ∀ w : Fin r → Fin n → Fin m,
    (∀ i, w i ∈ W) →
    (∀ j : Fin n, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
    ∀ a b, w a = w b

/-- A `k`-uniform `r`-sunflower-free set family on `Fin v`. -/
def SetFree (r k v : ℕ) (H : Finset (Finset (Fin v))) : Prop :=
  (∀ S ∈ H, S.card = k) ∧
  ∀ A : Fin r → Finset (Fin v),
    (∀ i, A i ∈ H) →
    (∀ a b c d : Fin r, a ≠ b → c ≠ d → A a ∩ A b = A c ∩ A d) →
    ∀ a b, A a = A b

/-- Standard 3-sunflower-free condition on a finite set family. -/
def TripleFree {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
    ¬ (A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C)

instance {α : Type*} [DecidableEq α] (F : Finset (Finset α)) :
    Decidable (TripleFree F) :=
  inferInstanceAs (Decidable (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
    ¬ (A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C)))

/-- For uniform families, `TripleFree` implies `SetFree 3`. -/
theorem setFree_three_of_tripleFree {k v : ℕ} {H : Finset (Finset (Fin v))}
    (hunif : ∀ S ∈ H, S.card = k) (hfree : TripleFree H) :
    SetFree 3 k v H := by
  refine ⟨hunif, ?_⟩
  intro A hA hpair
  have hneq : ∀ a b c : Fin 3, a ≠ b → A a = A b → A c = A a := by
    intro a b c hab heq
    by_cases hca : c = a
    · subst hca; rfl
    · have h1 := hpair a b a c hab (Ne.symm hca)
      rw [heq, inter_self] at h1
      have hsub : A b ⊆ A c := by
        intro x hx
        have : x ∈ A b ∩ A c := h1 ▸ hx
        exact (mem_inter.mp this).2
      have hcard : (A b).card = (A c).card := by
        rw [hunif _ (hA b), hunif _ (hA c)]
      exact (eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm.trans heq.symm
  by_cases h01 : A 0 = A 1
  · intro a b
    have h2 : A 2 = A 0 := hneq 0 1 2 (by decide) h01
    fin_cases a <;> fin_cases b <;> simp_all
  · by_cases h02 : A 0 = A 2
    · intro a b
      have h1 : A 1 = A 0 := hneq 0 2 1 (by decide) h02
      fin_cases a <;> fin_cases b <;> simp_all
    · by_cases h12 : A 1 = A 2
      · intro a b
        have h0 : A 0 = A 1 := hneq 1 2 0 (by decide) h12
        fin_cases a <;> fin_cases b <;> simp_all
      · exfalso
        exact hfree (A 0) (hA 0) (A 1) (hA 1) (A 2) (hA 2) h01 h02 h12
          ⟨hpair 0 1 0 2 (by decide) (by decide), hpair 0 1 1 2 (by decide) (by decide)⟩

/-! ## Set-to-word lifting -/

section Lift

/-- Embed `S ⊆ Fin v` into `Fin n` and place `u : Fin (n - k) → Fin m` on the complement,
shifting its alphabet to `{1, ..., m}` so that letter `0` marks membership in `S`. -/
noncomputable def liftWord {k v n m : ℕ} (hv : v ≤ n)
    (S : {S : Finset (Fin v) // S.card = k}) (u : Fin (n - k) → Fin m) :
    Fin n → Fin (m + 1) :=
  let S' : Finset (Fin n) := S.1.map (Fin.castLEEmb hv)
  have hcompl : S'ᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, S.2]
  let e : Fin (n - k) ≃o ↥(S'ᶜ) := S'ᶜ.orderIsoOfFin hcompl
  fun j =>
    if h : j ∈ S' then 0
    else (u (e.symm ⟨j, Finset.mem_compl.mpr h⟩)).succ

theorem liftWord_eq_zero_iff {k v n m : ℕ} (hv : v ≤ n)
    (S : {S : Finset (Fin v) // S.card = k}) (u : Fin (n - k) → Fin m) (j : Fin n) :
    liftWord hv S u j = 0 ↔ j ∈ S.1.map (Fin.castLEEmb hv) := by
  unfold liftWord
  split_ifs with h
  · simp [h]
  · simp [h, Fin.succ_ne_zero]

theorem liftWord_injective {k v n m : ℕ} (hv : v ≤ n) :
    Function.Injective (fun p : {S : Finset (Fin v) // S.card = k} × (Fin (n - k) → Fin m) =>
      liftWord hv p.1 p.2) := by
  rintro ⟨S₁, u₁⟩ ⟨S₂, u₂⟩ h
  dsimp only at h
  have hS' : S₁.1.map (Fin.castLEEmb hv) = S₂.1.map (Fin.castLEEmb hv) := by
    ext j
    rw [← liftWord_eq_zero_iff hv S₁ u₁ j, ← liftWord_eq_zero_iff hv S₂ u₂ j, h]
  have hS : S₁ = S₂ := by
    apply Subtype.ext
    ext x
    have := Finset.ext_iff.mp hS' (Fin.castLEEmb hv x)
    simpa only [Finset.mem_map, (Fin.castLEEmb hv).injective.eq_iff, exists_eq_right] using this
  subst hS
  refine Prod.ext rfl ?_
  funext idx
  let S' : Finset (Fin n) := S₁.1.map (Fin.castLEEmb hv)
  have hcompl : S'ᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, S₁.2]
  let e : Fin (n - k) ≃o ↥(S'ᶜ) := S'ᶜ.orderIsoOfFin hcompl
  have hj : (e idx).1 ∉ S' := Finset.mem_compl.mp (e idx).2
  have hval := congrFun h (e idx).1
  unfold liftWord at hval
  rw [dif_neg hj, dif_neg hj] at hval
  have hsucc : (u₁ (e.symm (e idx))).succ = (u₂ (e.symm (e idx))).succ := hval
  simpa using Fin.succ_injective _ hsucc

/-- Lifting a `k`-uniform `r`-sunflower-free set family `H` on `Fin v` with an `r`-free
word family `W` of length `n - k` produces an `r`-free word family of length `n` and
size `H.card * W.card`. -/
theorem exists_setToWordLift {r k v n m : ℕ} (hv : v ≤ n)
    {H : Finset (Finset (Fin v))} {W : Finset (Fin (n - k) → Fin m)}
    (hH : SetFree r k v H) (hW : WordFree r (n - k) m W) :
    ∃ F : Finset (Fin n → Fin (m + 1)),
      F.card = H.card * W.card ∧ WordFree r n (m + 1) F := by
  let Hsub : Finset {S : Finset (Fin v) // S.card = k} :=
    H.attach.map ⟨fun s => ⟨s.1, hH.1 s.1 s.2⟩, fun a b hab => by
      apply Subtype.ext
      exact congrArg (fun x : {S : Finset (Fin v) // S.card = k} => x.1) hab⟩
  let emb : ({S : Finset (Fin v) // S.card = k} × (Fin (n - k) → Fin m)) ↪
      (Fin n → Fin (m + 1)) :=
    ⟨fun p => liftWord hv p.1 p.2, liftWord_injective hv⟩
  refine ⟨(Hsub ×ˢ W).map emb, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_product]
    dsimp only [Hsub]
    rw [Finset.card_map, Finset.card_attach]
  · intro w hw hcol
    by_cases hr : r = 0
    · subst hr; intro a; exact a.elim0
    have hpre (i : Fin r) : ∃ p ∈ Hsub ×ˢ W, liftWord hv p.1 p.2 = w i :=
      Finset.mem_map.mp (hw i)
    choose p hp hread using hpre
    have hSm (i : Fin r) : (p i).1.1 ∈ H := by
      have hm := (Finset.mem_product.mp (hp i)).1
      obtain ⟨s, _, hs⟩ := Finset.mem_map.mp hm
      rw [← hs]
      exact s.2
    have hWm (i : Fin r) : (p i).2 ∈ W := (Finset.mem_product.mp (hp i)).2
    have hpair : ∀ a b c d : Fin r, a ≠ b → c ≠ d →
        (p a).1.1 ∩ (p b).1.1 = (p c).1.1 ∩ (p d).1.1 := by
      have hsub : ∀ a b c d : Fin r, a ≠ b →
          (p a).1.1 ∩ (p b).1.1 ⊆ (p c).1.1 ∩ (p d).1.1 := by
        intro a b c d hab x hx
        have hxa : x ∈ (p a).1.1 := (Finset.mem_inter.mp hx).1
        have hxb : x ∈ (p b).1.1 := (Finset.mem_inter.mp hx).2
        let j : Fin n := Fin.castLEEmb hv x
        have hwa : w a j = 0 := by
          rw [← hread a, liftWord_eq_zero_iff]
          exact Finset.mem_map.mpr ⟨x, hxa, rfl⟩
        have hwb : w b j = 0 := by
          rw [← hread b, liftWord_eq_zero_iff]
          exact Finset.mem_map.mpr ⟨x, hxb, rfl⟩
        have hconst : ∀ i l, w i j = w l j :=
          (hcol j).resolve_right (fun hinj => hab (hinj (hwa.trans hwb.symm)))
        have hwi : ∀ i, x ∈ (p i).1.1 := by
          intro i
          have h0 : liftWord hv (p i).1 (p i).2 j = 0 := by
            rw [hread i, hconst i a, hwa]
          rw [liftWord_eq_zero_iff] at h0
          obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h0
          have : y = x := (Fin.castLEEmb hv).injective hyx
          rwa [← this]
        exact Finset.mem_inter.mpr ⟨hwi c, hwi d⟩
      intro a b c d hab hcd
      exact Finset.Subset.antisymm (hsub a b c d hab) (hsub c d a b hcd)
    have hSeq : ∀ a b : Fin r, (p a).1 = (p b).1 := by
      intro a b
      exact Subtype.ext (hH.2 (fun i => (p i).1.1) hSm hpair a b)
    let i0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    let S0 := (p i0).1
    let S0' : Finset (Fin n) := S0.1.map (Fin.castLEEmb hv)
    have hcompl : S0'ᶜ.card = n - k := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, S0.2]
    let e : Fin (n - k) ≃o ↥(S0'ᶜ) := S0'ᶜ.orderIsoOfFin hcompl
    have hu_eq : ∀ i : Fin r, ∀ idx : Fin (n - k),
        w i (e idx).1 = ((p i).2 idx).succ := by
      intro i idx
      rw [← hread i]
      have hpS : (p i).1 = S0 := hSeq i i0
      rw [hpS]
      unfold liftWord
      have hj : (e idx).1 ∉ S0' := Finset.mem_compl.mp (e idx).2
      rw [dif_neg hj]
      show ((p i).2 (e.symm (e idx))).succ = ((p i).2 idx).succ
      rw [e.symm_apply_apply]
    have hcol_u : ∀ idx : Fin (n - k),
        (∀ a b, (p a).2 idx = (p b).2 idx) ∨ Function.Injective (fun i => (p i).2 idx) := by
      intro idx
      rcases hcol (e idx).1 with hc | hi
      · left
        intro a b
        have := hc a b
        rw [hu_eq a idx, hu_eq b idx] at this
        exact Fin.succ_injective _ this
      · right
        intro a b hab
        apply hi
        dsimp only at hab ⊢
        rw [hu_eq a idx, hu_eq b idx, hab]
    have hueq := hW (fun i => (p i).2) hWm hcol_u
    intro a b
    rw [← hread a, ← hread b, hSeq a b, hueq a b]

/-- Reindex a word family along an equality of word lengths. -/
theorem exists_wordFree_cast {r a b m : ℕ} (hab : a = b)
    {W : Finset (Fin a → Fin m)} (hW : WordFree r a m W) :
    ∃ W' : Finset (Fin b → Fin m), WordFree r b m W' ∧ W'.card = W.card := by
  subst hab
  exact ⟨W, hW, rfl⟩

/-- Iterating `exists_setToWordLift` `t` times gives an `r`-free word family of length
`v + t * k` and size `H.card ^ t`. -/
theorem iterated_setToWordLift {r k v : ℕ} {H : Finset (Finset (Fin v))}
    (hH : SetFree r k v H) :
    ∀ t : ℕ, ∃ (m : ℕ) (W : Finset (Fin (v + t * k) → Fin m)),
      WordFree r (v + t * k) m W ∧ W.card = H.card ^ t := by
  intro t
  induction t with
  | zero =>
    refine ⟨1, {fun _ => 0}, ?_, by simp⟩
    intro w hw _ a b
    have ha : w a = fun _ => 0 := Finset.mem_singleton.mp (hw a)
    have hb : w b = fun _ => 0 := Finset.mem_singleton.mp (hw b)
    rw [ha, hb]
  | succ t ih =>
    obtain ⟨m, W, hW, hcard⟩ := ih
    have hv : v ≤ v + (t + 1) * k := by omega
    have hsub : v + t * k = v + (t + 1) * k - k := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    obtain ⟨W', hW', hcard'⟩ := exists_wordFree_cast hsub hW
    obtain ⟨F, hFcard, hFfree⟩ := exists_setToWordLift hv hH hW'
    refine ⟨m + 1, F, hFfree, ?_⟩
    rw [hFcard, hcard', hcard, pow_succ']

end Lift

/-! ## Abbott–Hanson–Sauer substitution and disjoint doubling -/

section Substitution

/-- The six-vertex, ten-triple projective-plane triangulation. -/
def projectiveSeed : Finset (Finset (Fin 6)) :=
  {{0, 1, 5}, {0, 1, 3}, {1, 2, 5}, {1, 2, 4}, {2, 3, 5},
   {0, 2, 3}, {3, 4, 5}, {1, 3, 4}, {0, 4, 5}, {0, 2, 4}}

set_option maxRecDepth 2000 in
theorem projectiveSeed_props :
    projectiveSeed.card = 10 ∧
    (∀ A ∈ projectiveSeed, A.card = 3) ∧
    (∀ A ∈ projectiveSeed, ∀ B ∈ projectiveSeed, (A ∩ B).Nonempty) ∧
    TripleFree projectiveSeed := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Transfer a set family along an equivalence on the ground set. -/
def mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (F : Finset (Finset α)) : Finset (Finset β) :=
  F.map (Finset.mapEmbedding e.toEmbedding).toEmbedding

theorem mapFamily_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (F : Finset (Finset α)) : (mapFamily e F).card = F.card :=
  Finset.card_map _

theorem mapFamily_unif {α β : Type*} [DecidableEq α] [DecidableEq β] {k : ℕ}
    (e : α ≃ β) {F : Finset (Finset α)} (hu : ∀ A ∈ F, A.card = k) :
    ∀ B ∈ mapFamily e F, B.card = k := by
  intro B hB
  obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
  simpa [Finset.mapEmbedding_apply] using hu A hA

theorem mapFamily_inter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {F : Finset (Finset α)}
    (hi : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    ∀ A ∈ mapFamily e F, ∀ B ∈ mapFamily e F, (A ∩ B).Nonempty := by
  intro A hA B hB
  obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_map.mp hA
  obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
  obtain ⟨x, hx⟩ := hi A₀ hA₀ B₀ hB₀
  refine ⟨e x, Finset.mem_inter.mpr ?_⟩
  change e x ∈ A₀.map e.toEmbedding ∧ e x ∈ B₀.map e.toEmbedding
  exact ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_inter.mp hx).1, rfl⟩,
    Finset.mem_map.mpr ⟨x, (Finset.mem_inter.mp hx).2, rfl⟩⟩

theorem mapFamily_tripleFree {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {F : Finset (Finset α)} (hf : TripleFree F) :
    TripleFree (mapFamily e F) := by
  intro A hA B hB C hC hAB hAC hBC ⟨h1, h2⟩
  obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_map.mp hA
  obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
  obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_map.mp hC
  have hneq : A₀ ≠ B₀ ∧ A₀ ≠ C₀ ∧ B₀ ≠ C₀ :=
    ⟨fun h => hAB (by simp [h]), fun h => hAC (by simp [h]), fun h => hBC (by simp [h])⟩
  have heq : A₀ ∩ B₀ = A₀ ∩ C₀ ∧ A₀ ∩ B₀ = B₀ ∩ C₀ := by
    constructor <;> ext x
    · have := Finset.ext_iff.mp h1 (e x)
      simpa only [Finset.mem_inter, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
        Finset.mem_map_equiv, Equiv.symm_apply_apply] using this
    · have := Finset.ext_iff.mp h2 (e x)
      simpa only [Finset.mem_inter, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
        Finset.mem_map_equiv, Equiv.symm_apply_apply] using this
  exact hf A₀ hA₀ B₀ hB₀ C₀ hC₀ hneq.1 hneq.2.1 hneq.2.2 heq

/-- Disjoint doubling of an intersecting `TripleFree` family preserves uniformity and
`TripleFree`, and doubles the cardinality. -/
theorem exists_disjointDouble {u k : ℕ} {G : Finset (Finset (Fin u))}
    (hu : ∀ A ∈ G, A.card = k)
    (hi : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hf : TripleFree G) :
    ∃ D : Finset (Finset (Fin (u + u))),
      D.card = 2 * G.card ∧
      (∀ A ∈ D, A.card = k) ∧
      TripleFree D := by
  let inlEmb : Fin u ↪ Fin u ⊕ Fin u := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : Fin u ↪ Fin u ⊕ Fin u := ⟨Sum.inr, Sum.inr_injective⟩
  let leftEmb : Finset (Fin u) ↪ Finset (Fin u ⊕ Fin u) := (Finset.mapEmbedding inlEmb).toEmbedding
  let rightEmb : Finset (Fin u) ↪ Finset (Fin u ⊕ Fin u) := (Finset.mapEmbedding inrEmb).toEmbedding
  let GL := G.map leftEmb
  let GR := G.map rightEmb
  have hdisj_sets : ∀ A ∈ GL, ∀ B ∈ GR, A ∩ B = ∅ := by
    intro A hA B hB
    obtain ⟨A₀, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨B₀, _, rfl⟩ := Finset.mem_map.mp hB
    ext z
    rcases z with x | y
    · simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro _ hr
      change Sum.inl x ∈ B₀.map inrEmb at hr
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hr
      cases hEq
    · simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hl _
      change Sum.inr y ∈ A₀.map inlEmb at hl
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hl
      cases hEq
  have hne_LR : Disjoint GL GR := by
    rw [Finset.disjoint_left]
    intro A hAL hAR
    have hemp := hdisj_sets A hAL A hAR
    rw [inter_self] at hemp
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_map.mp hAL
    obtain ⟨x, hx⟩ := hi A₀ hA₀ A₀ hA₀
    have hmem : Sum.inl x ∈ leftEmb A₀ := by
      change Sum.inl x ∈ A₀.map inlEmb
      exact Finset.mem_map.mpr ⟨x, (Finset.mem_inter.mp hx).1, rfl⟩
    have : Sum.inl x ∈ (∅ : Finset (Fin u ⊕ Fin u)) := hemp ▸ hmem
    simp at this
  have hL_inter : ∀ A ∈ GL, ∀ B ∈ GL, (A ∩ B).Nonempty := by
    intro A hA B hB
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
    obtain ⟨x, hx⟩ := hi A₀ hA₀ B₀ hB₀
    refine ⟨Sum.inl x, Finset.mem_inter.mpr ?_⟩
    change Sum.inl x ∈ A₀.map inlEmb ∧ Sum.inl x ∈ B₀.map inlEmb
    exact ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_inter.mp hx).1, rfl⟩,
      Finset.mem_map.mpr ⟨x, (Finset.mem_inter.mp hx).2, rfl⟩⟩
  have hR_inter : ∀ A ∈ GR, ∀ B ∈ GR, (A ∩ B).Nonempty := by
    intro A hA B hB
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
    obtain ⟨x, hx⟩ := hi A₀ hA₀ B₀ hB₀
    refine ⟨Sum.inr x, Finset.mem_inter.mpr ?_⟩
    change Sum.inr x ∈ A₀.map inrEmb ∧ Sum.inr x ∈ B₀.map inrEmb
    exact ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_inter.mp hx).1, rfl⟩,
      Finset.mem_map.mpr ⟨x, (Finset.mem_inter.mp hx).2, rfl⟩⟩
  have hL_free : TripleFree GL := by
    intro A hA B hB C hC hAB hAC hBC ⟨h1, h2⟩
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
    obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_map.mp hC
    apply hf A₀ hA₀ B₀ hB₀ C₀ hC₀
      (fun h => hAB (by simp [h])) (fun h => hAC (by simp [h])) (fun h => hBC (by simp [h]))
    constructor <;> ext x
    · have := Finset.ext_iff.mp h1 (Sum.inl x)
      simpa only [Finset.mem_inter, leftEmb, RelEmbedding.coe_toEmbedding,
        Finset.mapEmbedding_apply, Finset.mem_map, inlEmb, Function.Embedding.coeFn_mk,
        Sum.inl.injEq, exists_eq_right] using this
    · have := Finset.ext_iff.mp h2 (Sum.inl x)
      simpa only [Finset.mem_inter, leftEmb, RelEmbedding.coe_toEmbedding,
        Finset.mapEmbedding_apply, Finset.mem_map, inlEmb, Function.Embedding.coeFn_mk,
        Sum.inl.injEq, exists_eq_right] using this
  have hR_free : TripleFree GR := by
    intro A hA B hB C hC hAB hAC hBC ⟨h1, h2⟩
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
    obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_map.mp hC
    apply hf A₀ hA₀ B₀ hB₀ C₀ hC₀
      (fun h => hAB (by simp [h])) (fun h => hAC (by simp [h])) (fun h => hBC (by simp [h]))
    constructor <;> ext x
    · have := Finset.ext_iff.mp h1 (Sum.inr x)
      simpa only [Finset.mem_inter, rightEmb, RelEmbedding.coe_toEmbedding,
        Finset.mapEmbedding_apply, Finset.mem_map, inrEmb, Function.Embedding.coeFn_mk,
        Sum.inr.injEq, exists_eq_right] using this
    · have := Finset.ext_iff.mp h2 (Sum.inr x)
      simpa only [Finset.mem_inter, rightEmb, RelEmbedding.coe_toEmbedding,
        Finset.mapEmbedding_apply, Finset.mem_map, inrEmb, Function.Embedding.coeFn_mk,
        Sum.inr.injEq, exists_eq_right] using this
  let U := GL ∪ GR
  have hU_card : U.card = 2 * G.card := by
    rw [Finset.card_union_of_disjoint hne_LR, Finset.card_map, Finset.card_map, two_mul]
  have hU_unif : ∀ A ∈ U, A.card = k := by
    intro A hA
    rcases Finset.mem_union.mp hA with h | h
    · obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_map.mp h
      simpa [leftEmb, Finset.mapEmbedding_apply] using hu A₀ hA₀
    · obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_map.mp h
      simpa [rightEmb, Finset.mapEmbedding_apply] using hu A₀ hA₀
  have hU_free : TripleFree U := by
    intro A hA B hB C hC hAB hAC hBC ⟨h1, h2⟩
    rcases Finset.mem_union.mp hA with hAL | hAR <;>
    rcases Finset.mem_union.mp hB with hBL | hBR <;>
    rcases Finset.mem_union.mp hC with hCL | hCR
    · exact hL_free A hAL B hBL C hCL hAB hAC hBC ⟨h1, h2⟩
    · exact (hL_inter A hAL B hBL).ne_empty (h1.trans (hdisj_sets A hAL C hCR))
    · exact (hL_inter A hAL C hCL).ne_empty (h1.symm.trans (hdisj_sets A hAL B hBR))
    · exact (hR_inter B hBR C hCR).ne_empty (h2.symm.trans (hdisj_sets A hAL B hBR))
    · exact (hL_inter B hBL C hCL).ne_empty (h2.symm.trans (by rw [inter_comm]; exact hdisj_sets B hBL A hAR))
    · exact (hR_inter A hAR C hCR).ne_empty (h1.symm.trans (by rw [inter_comm]; exact hdisj_sets B hBL A hAR))
    · exact (hR_inter A hAR B hBR).ne_empty (h1.trans (by rw [inter_comm]; exact hdisj_sets C hCL A hAR))
    · exact hR_free A hAR B hBR C hCR hAB hAC hBC ⟨h1, h2⟩
  let e : Fin u ⊕ Fin u ≃ Fin (u + u) := finSumFinEquiv
  exact ⟨mapFamily e U, by rw [mapFamily_card, hU_card],
    mapFamily_unif e hU_unif, mapFamily_tripleFree e hU_free⟩

/-- Substitute an intersecting `k₂`-uniform `TripleFree` family `H₂` into every point of an
intersecting `k₁`-uniform `TripleFree` family `H₁`. -/
theorem exists_setSubst {v₁ v₂ k₁ k₂ : ℕ}
    {H₁ : Finset (Finset (Fin v₁))} {H₂ : Finset (Finset (Fin v₂))}
    (hu₁ : ∀ A ∈ H₁, A.card = k₁)
    (hi₁ : ∀ A ∈ H₁, ∀ B ∈ H₁, (A ∩ B).Nonempty)
    (hf₁ : TripleFree H₁)
    (hu₂ : ∀ A ∈ H₂, A.card = k₂)
    (hi₂ : ∀ A ∈ H₂, ∀ B ∈ H₂, (A ∩ B).Nonempty)
    (hf₂ : TripleFree H₂) :
    ∃ G : Finset (Finset (Fin (v₁ * v₂))),
      G.card = H₁.card * H₂.card ^ k₁ ∧
      (∀ S ∈ G, S.card = k₁ * k₂) ∧
      (∀ S ∈ G, ∀ T ∈ G, (S ∩ T).Nonempty) ∧
      TripleFree G := by
  let mkSet (A : Finset (Fin v₁)) (f : ∀ x ∈ A, Finset (Fin v₂)) : Finset (Fin v₁ × Fin v₂) :=
    A.attach.biUnion (fun x => (f x.1 x.2).map ⟨fun y => (x.1, y), fun _ _ h => (Prod.mk.inj h).2⟩)
  have hmem_mk (A : Finset (Fin v₁)) (f : ∀ x ∈ A, Finset (Fin v₂)) (p : Fin v₁ × Fin v₂) :
      p ∈ mkSet A f ↔ ∃ hx : p.1 ∈ A, p.2 ∈ f p.1 hx := by
    simp only [mkSet, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_map,
      Subtype.exists]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      cases Prod.mk.inj hxy with
      | intro h1 h2 => subst h1; subst h2; exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨p.1, hx, p.2, hy, rfl⟩
  have hne_H₂ : ∀ B ∈ H₂, B.Nonempty := fun B hB => by
    obtain ⟨y, hy⟩ := hi₂ B hB B hB
    exact ⟨y, (Finset.mem_inter.mp hy).1⟩
  have hproj (A : Finset (Fin v₁)) (f : ∀ x ∈ A, Finset (Fin v₂))
      (hf : ∀ x hx, f x hx ∈ H₂) :
      (mkSet A f).image Prod.fst = A := by
    ext x
    simp only [Finset.mem_image, Prod.exists, hmem_mk]
    constructor
    · rintro ⟨x', y, ⟨hx', _⟩, rfl⟩; exact hx'
    · intro hx
      obtain ⟨y, hy⟩ := hne_H₂ _ (hf x hx)
      exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
  have hfiber (A : Finset (Fin v₁)) (f : ∀ x ∈ A, Finset (Fin v₂)) (x : Fin v₁) (hx : x ∈ A) :
      ((mkSet A f).filter (fun p => p.1 = x)).image Prod.snd = f x hx := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Prod.exists, hmem_mk]
    constructor
    · rintro ⟨x', y', ⟨⟨hx', hy'⟩, rfl⟩, rfl⟩; exact hy'
    · intro hy
      exact ⟨x, y, ⟨⟨hx, hy⟩, rfl⟩, rfl⟩
  have hcard_mk (A : Finset (Fin v₁)) (hA : A ∈ H₁)
      (f : ∀ x ∈ A, Finset (Fin v₂)) (hf : ∀ x hx, f x hx ∈ H₂) :
      (mkSet A f).card = k₁ * k₂ := by
    unfold mkSet
    rw [Finset.card_biUnion]
    · simp only [Finset.card_map]
      have hconst : ∀ x ∈ A.attach, (f x.1 x.2).card = k₂ := fun x _ => hu₂ _ (hf x.1 x.2)
      rw [Finset.sum_const_nat hconst, Finset.card_attach, hu₁ A hA]
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hpx hpy
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hpx
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hpy
      exact hxy (Subtype.ext (Prod.mk.inj hEq).1.symm)
  let block (A : Finset (Fin v₁)) : Finset (Finset (Fin v₁ × Fin v₂)) :=
    (A.pi fun _ => H₂).image (mkSet A)
  have hblock_card (A : Finset (Fin v₁)) (hA : A ∈ H₁) : (block A).card = H₂.card ^ k₁ := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_pi, Finset.prod_const, hu₁ A hA]
    · intro f _ g _ heq
      funext x hx
      have h1 := hfiber A f x hx
      have h2 := hfiber A g x hx
      rw [heq] at h1
      exact h1.symm.trans h2
  let Gprod : Finset (Finset (Fin v₁ × Fin v₂)) := H₁.biUnion block
  have hGprod_card : Gprod.card = H₁.card * H₂.card ^ k₁ := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_const_nat hblock_card]
    · intro A hA B hB hAB
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S hSA hSB
      obtain ⟨f, hfp, rfl⟩ := Finset.mem_image.mp hSA
      obtain ⟨g, hgp, hEq⟩ := Finset.mem_image.mp hSB
      have hp1 := hproj A f (Finset.mem_pi.mp hfp)
      have hp2 := hproj B g (Finset.mem_pi.mp hgp)
      rw [hEq] at hp2
      exact hAB (hp1.symm.trans hp2)
  have hGprod_unif : ∀ S ∈ Gprod, S.card = k₁ * k₂ := by
    intro S hS
    obtain ⟨A, hA, hSb⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨f, hfp, rfl⟩ := Finset.mem_image.mp hSb
    exact hcard_mk A hA f (Finset.mem_pi.mp hfp)
  have hGprod_inter : ∀ S ∈ Gprod, ∀ T ∈ Gprod, (S ∩ T).Nonempty := by
    intro S hS T hT
    obtain ⟨A, hA, hSb⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨f, hfp, rfl⟩ := Finset.mem_image.mp hSb
    obtain ⟨B, hB, hTb⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨g, hgp, rfl⟩ := Finset.mem_image.mp hTb
    obtain ⟨x, hx⟩ := hi₁ A hA B hB
    have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
    have hxB : x ∈ B := (Finset.mem_inter.mp hx).2
    obtain ⟨y, hy⟩ := hi₂ _ (Finset.mem_pi.mp hfp x hxA) _ (Finset.mem_pi.mp hgp x hxB)
    refine ⟨(x, y), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact (hmem_mk A f (x, y)).mpr ⟨hxA, (Finset.mem_inter.mp hy).1⟩
    · exact (hmem_mk B g (x, y)).mpr ⟨hxB, (Finset.mem_inter.mp hy).2⟩
  have hGprod_free : TripleFree Gprod := by
    intro S₁ hS₁ S₂ hS₂ S₃ hS₃ h12 h13 h23 ⟨heq1, heq2⟩
    obtain ⟨A₁, hA₁, hS₁b⟩ := Finset.mem_biUnion.mp hS₁
    obtain ⟨f₁, hfp₁, rfl⟩ := Finset.mem_image.mp hS₁b
    obtain ⟨A₂, hA₂, hS₂b⟩ := Finset.mem_biUnion.mp hS₂
    obtain ⟨f₂, hfp₂, rfl⟩ := Finset.mem_image.mp hS₂b
    obtain ⟨A₃, hA₃, hS₃b⟩ := Finset.mem_biUnion.mp hS₃
    obtain ⟨f₃, hfp₃, rfl⟩ := Finset.mem_image.mp hS₃b
    have hproj_inter : ∀ (A B : Finset (Fin v₁))
        (f : ∀ x ∈ A, Finset (Fin v₂)) (g : ∀ x ∈ B, Finset (Fin v₂)),
        (∀ x hx, f x hx ∈ H₂) → (∀ x hx, g x hx ∈ H₂) →
        (mkSet A f ∩ mkSet B g).image Prod.fst = A ∩ B := by
      intro A B f g hfm hgm
      ext x
      simp only [Finset.mem_image, Finset.mem_inter, Prod.exists, hmem_mk]
      constructor
      · rintro ⟨x', y, ⟨⟨hxA, _⟩, ⟨hxB, _⟩⟩, rfl⟩; exact ⟨hxA, hxB⟩
      · rintro ⟨hxA, hxB⟩
        obtain ⟨y, hy⟩ := hi₂ _ (hfm x hxA) _ (hgm x hxB)
        exact ⟨x, y, ⟨⟨hxA, (Finset.mem_inter.mp hy).1⟩, ⟨hxB, (Finset.mem_inter.mp hy).2⟩⟩, rfl⟩
    have hA_inter1 : A₁ ∩ A₂ = A₁ ∩ A₃ := by
      rw [← hproj_inter A₁ A₂ f₁ f₂ (Finset.mem_pi.mp hfp₁) (Finset.mem_pi.mp hfp₂),
          ← hproj_inter A₁ A₃ f₁ f₃ (Finset.mem_pi.mp hfp₁) (Finset.mem_pi.mp hfp₃), heq1]
    have hA_inter2 : A₁ ∩ A₂ = A₂ ∩ A₃ := by
      rw [← hproj_inter A₁ A₂ f₁ f₂ (Finset.mem_pi.mp hfp₁) (Finset.mem_pi.mp hfp₂),
          ← hproj_inter A₂ A₃ f₂ f₃ (Finset.mem_pi.mp hfp₂) (Finset.mem_pi.mp hfp₃), heq2]
    have hA_eq : A₁ = A₂ ∧ A₁ = A₃ := by
      have hfrom : ∀ X Y Z : Finset (Fin v₁), X ∈ H₁ → Y ∈ H₁ → Z ∈ H₁ →
          X = Y → X ∩ Y = X ∩ Z → X = Z := by
        intro X Y Z hX hY hZ hXY hXZ
        subst hXY
        rw [inter_self] at hXZ
        have hsub : X ⊆ Z := fun x hx => (Finset.mem_inter.mp (hXZ ▸ hx)).2
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hu₁ X hX, hu₁ Z hZ])
      by_cases h12A : A₁ = A₂
      · exact ⟨h12A, hfrom A₁ A₂ A₃ hA₁ hA₂ hA₃ h12A hA_inter1⟩
      · by_cases h13A : A₁ = A₃
        · exact ⟨(hfrom A₁ A₃ A₂ hA₁ hA₃ hA₂ h13A hA_inter1.symm), h13A⟩
        · by_cases h23A : A₂ = A₃
          · have h21 := hfrom A₂ A₃ A₁ hA₂ hA₃ hA₁ h23A (by rw [inter_comm A₂ A₁]; exact hA_inter2.symm)
            exact ⟨h21.symm, h21.symm.trans h23A⟩
          · exact absurd ⟨hA_inter1, hA_inter2⟩ (hf₁ A₁ hA₁ A₂ hA₂ A₃ hA₃ h12A h13A h23A)
    rcases hA_eq with ⟨rfl, rfl⟩
    have hfib_inter : ∀ (f g : ∀ x ∈ A₁, Finset (Fin v₂)) (x : Fin v₁) (hx : x ∈ A₁),
        ((mkSet A₁ f ∩ mkSet A₁ g).filter (fun p => p.1 = x)).image Prod.snd =
          f x hx ∩ g x hx := by
      intro f g x hx
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter, Prod.exists, hmem_mk]
      constructor
      · rintro ⟨x', y', ⟨⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩, rfl⟩, rfl⟩; exact ⟨hy1, hy2⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨x, y, ⟨⟨⟨hx, hy1⟩, ⟨hx, hy2⟩⟩, rfl⟩, rfl⟩
    have hfeq : ∀ x (hx : x ∈ A₁), f₁ x hx = f₂ x hx ∧ f₁ x hx = f₃ x hx := by
      intro x hx
      have h1 : f₁ x hx ∩ f₂ x hx = f₁ x hx ∩ f₃ x hx := by
        rw [← hfib_inter f₁ f₂ x hx, ← hfib_inter f₁ f₃ x hx, heq1]
      have h2 : f₁ x hx ∩ f₂ x hx = f₂ x hx ∩ f₃ x hx := by
        rw [← hfib_inter f₁ f₂ x hx, ← hfib_inter f₂ f₃ x hx, heq2]
      have hm1 := Finset.mem_pi.mp hfp₁ x hx
      have hm2 := Finset.mem_pi.mp hfp₂ x hx
      have hm3 := Finset.mem_pi.mp hfp₃ x hx
      have hfrom₂ : ∀ X Y Z : Finset (Fin v₂), X ∈ H₂ → Y ∈ H₂ → Z ∈ H₂ →
          X = Y → X ∩ Y = X ∩ Z → X = Z := by
        intro X Y Z hX hY hZ hXY hXZ
        subst hXY
        rw [inter_self] at hXZ
        have hsub : X ⊆ Z := fun y hy => (Finset.mem_inter.mp (hXZ ▸ hy)).2
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hu₂ X hX, hu₂ Z hZ])
      by_cases e12 : f₁ x hx = f₂ x hx
      · exact ⟨e12, hfrom₂ _ _ _ hm1 hm2 hm3 e12 h1⟩
      · by_cases e13 : f₁ x hx = f₃ x hx
        · exact ⟨hfrom₂ _ _ _ hm1 hm3 hm2 e13 h1.symm, e13⟩
        · by_cases e23 : f₂ x hx = f₃ x hx
          · have e21 := hfrom₂ _ _ _ hm2 hm3 hm1 e23 (by rw [inter_comm (f₂ x hx) (f₁ x hx)]; exact h2.symm)
            exact ⟨e21.symm, e21.symm.trans e23⟩
          · exact absurd ⟨h1, h2⟩ (hf₂ _ hm1 _ hm2 _ hm3 e12 e13 e23)
    apply h12
    ext p
    simp only [hmem_mk]
    constructor
    · rintro ⟨hx, hy⟩; exact ⟨hx, (hfeq p.1 hx).1 ▸ hy⟩
    · rintro ⟨hx, hy⟩; exact ⟨hx, (hfeq p.1 hx).1.symm ▸ hy⟩
  let e : Fin v₁ × Fin v₂ ≃ Fin (v₁ * v₂) := finProdFinEquiv
  exact ⟨mapFamily e Gprod, by rw [mapFamily_card, hGprod_card],
    mapFamily_unif e hGprod_unif, mapFamily_inter e hGprod_inter,
    mapFamily_tripleFree e hGprod_free⟩

/-- Iterated Abbott–Hanson–Sauer intersecting 3-sunflower-free set families:
at step `s`, width is `3 ^ s` and `H.card ^ 2 * 10 = 10 ^ (3 ^ s)`. -/
theorem exists_ahs_intersecting (s : ℕ) :
    ∃ (v : ℕ) (H : Finset (Finset (Fin v))),
      (∀ A ∈ H, A.card = 3 ^ s) ∧
      (∀ A ∈ H, ∀ B ∈ H, (A ∩ B).Nonempty) ∧
      TripleFree H ∧
      H.card ^ 2 * 10 = 10 ^ (3 ^ s) := by
  induction s with
  | zero =>
    refine ⟨1, {{0}}, ?_, ?_, ?_, by decide⟩
    · intro A hA; rw [Finset.mem_singleton.mp hA]; decide
    · intro A hA B hB
      rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]
      exact ⟨0, by decide⟩
    · intro A hA B hB _ _ hAB _ _ _
      exact absurd ((Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm) hAB
  | succ s ih =>
    obtain ⟨v, H, hu, hi, hf, hcard⟩ := ih
    obtain ⟨h10, hu0, hi0, hf0⟩ := projectiveSeed_props
    obtain ⟨G, hGcard, hGunif, hGinter, hGfree⟩ :=
      exists_setSubst hu0 hi0 hf0 hu hi hf
    refine ⟨6 * v, G, ?_, hGinter, hGfree, ?_⟩
    · intro S hS
      rw [hGunif S hS, pow_succ']
    · rw [hGcard, h10]
      calc
        (10 * H.card ^ 3) ^ 2 * 10 = (H.card ^ 2 * 10) ^ 3 := by ring
        _ = (10 ^ (3 ^ s)) ^ 3 := by rw [hcard]
        _ = 10 ^ (3 ^ (s + 1)) := by rw [← pow_mul, mul_comm (3 ^ s) 3, ← pow_succ']

/-- Width-9 family of 20,000 sets on 72 vertices (S1), fully formalized. -/
theorem exists_width9_20000 :
    ∃ G : Finset (Finset (Fin 72)),
      G.card = 20000 ∧ SetFree 3 9 72 G := by
  obtain ⟨h10, hu0, hi0, hf0⟩ := projectiveSeed_props
  obtain ⟨S, hScard, hSunif, hSinter, hSfree⟩ := exists_setSubst hu0 hi0 hf0 hu0 hi0 hf0
  obtain ⟨D, hDcard, hDunif, hDfree⟩ := exists_disjointDouble hSunif hSinter hSfree
  refine ⟨D, ?_, setFree_three_of_tripleFree hDunif hDfree⟩
  rw [hDcard, hScard, h10]
  norm_num

/-! ## Disproof of `D = 3` and the `√10` asymptotic lower bound in word space -/

/-- Bernoulli's inequality in `ℕ`: `(a + d) ^ N ≥ a ^ N + N * d * a ^ (N - 1)`. -/
theorem nat_bernoulli (a d : ℕ) : ∀ N : ℕ, a ^ N + N * d * a ^ (N - 1) ≤ (a + d) ^ N := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ N =>
      calc
        a ^ (N + 2) + (N + 2) * d * a ^ (N + 1)
            ≤ a ^ (N + 2) + (N + 2) * d * a ^ (N + 1) + (N + 1) * d ^ 2 * a ^ N :=
          Nat.le_add_right _ _
        _ = (a ^ (N + 1) + (N + 1) * d * a ^ N) * (a + d) := by ring
        _ ≤ (a + d) ^ (N + 1) * (a + d) := Nat.mul_le_mul_right _ ih
        _ = (a + d) ^ (N + 2) := by ring

theorem three_pow_1126_lt_20000_pow_125 : 3 ^ 1126 < 20000 ^ 125 := by
  have h1 : (3 ^ 9) ^ 125 + 125 * 317 * (3 ^ 9) ^ 124 ≤ (3 ^ 9 + 317) ^ 125 :=
    nat_bernoulli (3 ^ 9) 317 125
  have h2 : 3 ^ 9 + 317 = 20000 := by decide
  rw [h2] at h1
  have h3 : 2 * (3 ^ 9) < 125 * 317 := by decide
  have hpos : 0 < (3 ^ 9) ^ 124 := pow_pos (by decide) 124
  have h4 : 2 * (3 ^ 9) ^ 125 < 125 * 317 * (3 ^ 9) ^ 124 := by
    calc
      2 * (3 ^ 9) ^ 125 = (2 * 3 ^ 9) * (3 ^ 9) ^ 124 := by
        rw [mul_assoc, ← pow_succ']
      _ < (125 * 317) * (3 ^ 9) ^ 124 := Nat.mul_lt_mul_of_pos_right h3 hpos
  have h5 : 3 ^ 1126 = (3 ^ 9) ^ 125 + 2 * (3 ^ 9) ^ 125 := by
    rw [← pow_mul]
    have : 3 ^ 1126 = 3 * 3 ^ 1125 := by rw [← pow_succ']
    omega
  omega

/-- Every integer base `D` valid for `WordFree 3 n m` satisfies `4 ≤ D`.
This refutes the sharp `D = 3` hypothesis for three-petal word-space sunflowers. -/
theorem word_base_ge_four_three (D : ℕ)
    (hD : ∀ (n m : ℕ) (W : Finset (Fin n → Fin m)), WordFree 3 n m W → W.card ≤ D ^ n) :
    4 ≤ D := by
  by_contra hlt
  suffices ∀ (b t k : ℕ), b = 3 → t = 125 * 73 → k = 1126 * 73 → D ≤ b → False from
    this 3 (125 * 73) (1126 * 73) rfl rfl rfl (by omega)
  intro b t k hb ht hk hDb
  obtain ⟨G, hGcard, hGfree⟩ := exists_width9_20000
  obtain ⟨m, W, hWfree, hWcard⟩ := iterated_setToWordLift hGfree t
  have hbound : W.card ≤ b ^ (72 + t * 9) :=
    (hD _ m W hWfree).trans (Nat.pow_le_pow_left hDb _)
  rw [hWcard, hGcard] at hbound
  have hstep : b ^ k < 20000 ^ t := by
    rw [hb, ht, hk]
    have h1 : (3 ^ 1126) ^ 73 < (20000 ^ 125) ^ 73 :=
      Nat.pow_lt_pow_left three_pow_1126_lt_20000_pow_125 (by decide)
    simpa only [← pow_mul] using h1
  have hexp : 72 + t * 9 ≤ k := by omega
  have hmono : b ^ (72 + t * 9) ≤ b ^ k :=
    Nat.pow_le_pow_right (by omega) hexp
  exact absurd (hbound.trans hmono) (not_le.mpr hstep)

/-- For every rational `p / q < √10`, there exists a 3-free word family of length `n`
with size strictly exceeding `(p / q) ^ n` (i.e. `p ^ n < W.card * q ^ n`). -/
theorem word_base_beats_lt_sqrt10 (p q : ℕ) (hq : 0 < q) (hlt : p ^ 2 < 10 * q ^ 2) :
    ∃ (n m : ℕ) (W : Finset (Fin n → Fin m)),
      WordFree 3 n m W ∧ p ^ n < W.card * q ^ n := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, 1, {fun _ => 0}, ?_, ?_⟩
    · intro w hw _ a b
      exact (Finset.mem_singleton.mp (hw a)).trans (Finset.mem_singleton.mp (hw b)).symm
    · simp [hq]
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have hratio : p ^ 2 + 1 ≤ 10 * q ^ 2 := hlt
  have hgrow : ∀ N : ℕ, (p ^ 2) ^ N + N * (p ^ 2) ^ (N - 1) ≤ (10 * q ^ 2) ^ N := fun N => by
    have h := nat_bernoulli (p ^ 2) 1 N
    simp only [mul_one] at h
    exact h.trans (Nat.pow_le_pow_left hratio N)
  let s := 10 * p ^ 2
  have hs_le : 10 * p ^ 2 ≤ 3 ^ s := by
    have h2 : ∀ a : ℕ, a ≤ 3 ^ a := fun a => by
      induction a with
      | zero => decide
      | succ a iha =>
        have hpos : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by decide)
        have h3 : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
        omega
    exact h2 s
  obtain ⟨v, H, hu, hi, hf, hHcard⟩ := exists_ahs_intersecting s
  have hH_gt : p ^ (3 ^ s) < H.card * q ^ (3 ^ s) := by
    have hsq : (p ^ (3 ^ s)) ^ 2 * 10 < (H.card * q ^ (3 ^ s)) ^ 2 * 10 := by
      have hL : (p ^ (3 ^ s)) ^ 2 * 10 = 10 * (p ^ 2) ^ (3 ^ s) := by
        rw [← pow_mul, mul_comm (3 ^ s) 2, pow_mul, mul_comm]
      have hR : (H.card * q ^ (3 ^ s)) ^ 2 * 10 = (10 * q ^ 2) ^ (3 ^ s) := by
        calc
          (H.card * q ^ (3 ^ s)) ^ 2 * 10 = (H.card ^ 2 * 10) * (q ^ 2) ^ (3 ^ s) := by
            rw [mul_pow, ← pow_mul, mul_comm (3 ^ s) 2, pow_mul]; ring
          _ = 10 ^ (3 ^ s) * (q ^ 2) ^ (3 ^ s) := by rw [hHcard]
          _ = (10 * q ^ 2) ^ (3 ^ s) := by rw [← mul_pow]
      rw [hL, hR]
      have h1 := hgrow (3 ^ s)
      have h3s_pos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
      have hmul : 10 * (p ^ 2) ^ (3 ^ s) ≤ 3 ^ s * (p ^ 2) ^ (3 ^ s - 1) := by
        calc
          10 * (p ^ 2) ^ (3 ^ s) = (10 * p ^ 2) * (p ^ 2) ^ (3 ^ s - 1) := by
            rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel h3s_pos]
          _ ≤ 3 ^ s * (p ^ 2) ^ (3 ^ s - 1) := Nat.mul_le_mul_right _ hs_le
      have hpos : 0 < (p ^ 2) ^ (3 ^ s) := pow_pos (pow_pos hp_pos 2) _
      omega
    by_contra hle
    push Not at hle
    have := Nat.mul_le_mul_right 10 (Nat.pow_le_pow_left hle 2)
    omega
  have hH_setFree : SetFree 3 (3 ^ s) v H := setFree_three_of_tripleFree hu hf
  have hstep_ratio : p ^ (3 ^ s) + 1 ≤ H.card * q ^ (3 ^ s) := hH_gt
  have hgrow2 : ∀ t : ℕ, (p ^ (3 ^ s)) ^ t + t * (p ^ (3 ^ s)) ^ (t - 1) ≤
      (H.card * q ^ (3 ^ s)) ^ t := fun t => by
    have h := nat_bernoulli (p ^ (3 ^ s)) 1 t
    simp only [mul_one] at h
    exact h.trans (Nat.pow_le_pow_left hstep_ratio t)
  let t := p ^ (v + 3 ^ s) + 1
  obtain ⟨m, W, hWfree, hWcard⟩ := iterated_setToWordLift hH_setFree t
  refine ⟨v + t * 3 ^ s, m, W, hWfree, ?_⟩
  rw [hWcard]
  have hqv : 1 ≤ q ^ v := Nat.one_le_pow v q hq
  have h1 := hgrow2 t
  have ht_pos : 1 ≤ t := by omega
  have hmul2 : p ^ v * (p ^ (3 ^ s)) ^ t ≤ t * (p ^ (3 ^ s)) ^ (t - 1) := by
    calc
      p ^ v * (p ^ (3 ^ s)) ^ t = (p ^ v * p ^ (3 ^ s)) * (p ^ (3 ^ s)) ^ (t - 1) := by
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel ht_pos]
      _ = p ^ (v + 3 ^ s) * (p ^ (3 ^ s)) ^ (t - 1) := by rw [← pow_add]
      _ ≤ t * (p ^ (3 ^ s)) ^ (t - 1) := Nat.mul_le_mul_right _ (by omega)
  have hpos2 : 0 < (p ^ (3 ^ s)) ^ t := pow_pos (pow_pos hp_pos _) _
  have hstrict : p ^ (v + t * 3 ^ s) < H.card ^ t * (q ^ (3 ^ s)) ^ t := by
    rw [pow_add, mul_comm t (3 ^ s), pow_mul, ← mul_pow]
    omega
  calc
    p ^ (v + t * 3 ^ s) < H.card ^ t * (q ^ (3 ^ s)) ^ t := hstrict
    _ = H.card ^ t * (1 * (q ^ (3 ^ s)) ^ t) := by rw [one_mul]
    _ ≤ H.card ^ t * (q ^ v * (q ^ (3 ^ s)) ^ t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hqv)
    _ = H.card ^ t * q ^ (v + t * 3 ^ s) := by
      rw [← pow_mul, mul_comm (3 ^ s) t, ← pow_add]

end Substitution

end SunflowerLift
