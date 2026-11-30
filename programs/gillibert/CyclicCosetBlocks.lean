import Mathlib

/-!
# Directed Hamiltonian blocks in cyclic coset order

The subgroup need not be normal. Left translates of an identity-starting path ending
at `p` are linked by the same right generator `s` when their representatives are
successive powers of `p * s`.
-/

namespace Gillibert

open scoped Pointwise

variable {G : Type*} [Group G]

/-- The set product of two permuting subgroups is their join. -/
theorem coe_sup_of_permuting (A B : Subgroup G)
    (h : (A : Set G) * B = (B : Set G) * A) :
    (↑(A ⊔ B) : Set G) = (A : Set G) * B := by
  rw [Subgroup.sup_eq_closure_mul]
  refine Set.Subset.antisymm (fun x hx => ?_) Subgroup.subset_closure
  induction hx using Subgroup.closure_induction'' with
  | one => exact ⟨1, A.one_mem, 1, B.one_mem, one_mul 1⟩
  | mem _ hx => exact hx
  | inv_mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [mul_inv_rev, h]
    exact Set.mul_mem_mul (B.inv_mem hb) (A.inv_mem ha)
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    have hbc : b * c ∈ (A : Set G) * B := h.symm ▸ Set.mul_mem_mul hb hc
    obtain ⟨e, he, f, hf, hef⟩ := hbc
    refine ⟨a * e, A.mul_mem ha he, f * d, B.mul_mem hf hd, ?_⟩
    change e * f = b * c at hef
    change (a * e) * (f * d) = (a * b) * (c * d)
    calc
      (a * e) * (f * d) = a * ((e * f) * d) := by simp only [mul_assoc]
      _ = (a * b) * (c * d) := by
        rw [hef, mul_assoc b c, mul_assoc a b]

/-- List the left translates by consecutive powers of the block stride. -/
def cyclicBlocks (a : G) (q : ℕ) (l : List G) : List G :=
  (List.range q).flatMap fun i => l.map (fun x => a ^ i * x)

@[simp] theorem mem_cyclicBlocks {a : G} {q : ℕ} {l : List G} {x : G} :
    x ∈ cyclicBlocks a q l ↔ ∃ i < q, ∃ y ∈ l, a ^ i * y = x := by
  simp [cyclicBlocks]

@[simp] theorem length_cyclicBlocks (a : G) (q : ℕ) (l : List G) :
    (cyclicBlocks a q l).length = q * l.length := by
  rw [cyclicBlocks, List.length_flatMap]
  simp

/-- Finite powers of a stride give distinct representatives if it never
returns to the subgroup in fewer than `q` positive steps. -/
theorem cyclicCoords_injective (H : Subgroup G) (a : G) (q : ℕ)
    (hq : ∀ n, 0 < n → n < q → a ^ n ∉ H) :
    Function.Injective (fun u : Fin q × H => a ^ (u.1 : ℕ) * (u.2 : G)) := by
  intro u v huv
  have le_imp (i j : Fin q) (x y : H) (hij : i ≤ j)
      (he : a ^ (i : ℕ) * (x : G) = a ^ (j : ℕ) * (y : G)) : i = j := by
    by_contra hne
    have hlt : (i : ℕ) < (j : ℕ) := lt_of_le_of_ne hij (fun h => hne (Fin.ext h))
    have hj : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by omega
    have hxy : (x : G) = a ^ ((j : ℕ) - (i : ℕ)) * (y : G) := by
      apply mul_left_cancel (a := a ^ (i : ℕ))
      rw [← mul_assoc, ← pow_add, ← hj]
      exact he
    apply hq ((j : ℕ) - (i : ℕ)) (by omega) (by have := j.isLt; omega)
    have hdiff : a ^ ((j : ℕ) - (i : ℕ)) = (x : G) * (y : G)⁻¹ := by
      rw [hxy]
      simp [mul_assoc]
    rw [hdiff]
    exact H.mul_mem x.property (H.inv_mem y.property)
  have hidx : u.1 = v.1 := by
    rcases le_total u.1 v.1 with h | h
    · exact le_imp u.1 v.1 u.2 v.2 h huv
    · exact (le_imp v.1 u.1 v.2 u.2 h huv.symm).symm
  refine Prod.ext hidx (Subtype.ext ?_)
  apply mul_left_cancel (a := a ^ (v.1 : ℕ))
  simpa only [hidx] using huv

/-- If the cyclic subgroup times `H` covers the group, a least return
time produces a transversal, without using a quotient group. -/
theorem exists_cyclicCoords_bijective [Finite G] (H : Subgroup G) (a : G)
    (hcover : ∀ x : G, ∃ i : ℤ, ∃ y : H, a ^ i * (y : G) = x) :
    ∃ q : ℕ, 0 < q ∧
      Function.Bijective (fun u : Fin q × H => a ^ (u.1 : ℕ) * (u.2 : G)) := by
  classical
  have hex : ∃ q : ℕ, 0 < q ∧ a ^ q ∈ H :=
    ⟨orderOf a, orderOf_pos a, pow_orderOf_eq_one a ▸ H.one_mem⟩
  let q := Nat.find hex
  have hq : 0 < q ∧ a ^ q ∈ H := Nat.find_spec hex
  refine ⟨q, hq.1, cyclicCoords_injective H a q ?_, ?_⟩
  · intro n hn hnq hmem
    exact Nat.find_min hex hnq ⟨hn, hmem⟩
  · intro x
    obtain ⟨i, y, rfl⟩ := hcover x
    have hnonneg : 0 ≤ i % (q : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : i % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
    let j : Fin q := ⟨(i % (q : ℤ)).toNat, by omega⟩
    let z : H := ⟨(a ^ q) ^ (i / (q : ℤ)) * (y : G),
      H.mul_mem (H.zpow_mem hq.2 _) y.property⟩
    refine ⟨(j, z), ?_⟩
    have hj : ((j : ℕ) : ℤ) = i % (q : ℤ) := Int.toNat_of_nonneg hnonneg
    change a ^ (j : ℕ) * ((a ^ q) ^ (i / (q : ℤ)) * (y : G)) = a ^ i * (y : G)
    rw [← mul_assoc, ← zpow_natCast a (j : ℕ), hj, ← zpow_natCast a q,
      ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]

/-- The joins in the flattened list all have the prescribed right label. -/
theorem cyclicBlocks_isChain (D : Set G) (s p : G) (hs : s ∈ D)
    (l : List G) (hl : l.IsChain (fun x y => x⁻¹ * y ∈ D))
    (hh : l.head? = some 1) (ht : l.getLast? = some p) (q : ℕ) :
    (cyclicBlocks (p * s) q l).IsChain (fun x y => x⁻¹ * y ∈ D) := by
  let block (i : ℕ) := l.map (fun x => (p * s) ^ i * x)
  change ((List.range q).map block).flatten.IsChain _
  have hne : [] ∉ (List.range q).map block := by
    intro h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    have := congrArg List.head? hi
    simp [block, hh] at this
  apply (List.isChain_flatten hne).mpr
  constructor
  · intro row hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    apply (List.isChain_map _).mpr
    exact hl.imp (fun x y h => by simpa [mul_inv_rev, mul_assoc] using h)
  · rw [List.isChain_map, List.isChain_range]
    intro i _ x hx y hy
    have hx' : (p * s) ^ i * p = x := by simpa [block, ht, eq_comm] using hx
    have hy' : (p * s) ^ (i + 1) = y := by simpa [block, hh, eq_comm] using hy
    rw [← hx', ← hy', pow_succ]
    simpa [mul_inv_rev, mul_assoc] using hs

/-- One directed subgroup-enlargement step. The only coverage assumption is
the cyclic-subgroup product factorization of the ambient group. -/
theorem exists_cyclicBlock_path [Finite G] (H : Subgroup G) (D : Set G) (s p : G)
    (hs : s ∈ D) (l : List G) (hl : l.IsChain (fun x y => x⁻¹ * y ∈ D))
    (hh : l.head? = some 1) (ht : l.getLast? = some p)
    (hnd : l.Nodup) (hH : ∀ x : G, x ∈ l ↔ x ∈ H)
    (hcover : ∀ x : G, ∃ i : ℤ, ∃ y : H, (p * s) ^ i * (y : G) = x) :
    ∃ q : ℕ, 0 < q ∧
      let L := cyclicBlocks (p * s) q l
      L.Nodup ∧ (∀ x : G, x ∈ L) ∧ L.IsChain (fun x y => x⁻¹ * y ∈ D) := by
  obtain ⟨q, hq, hinj, hsurj⟩ := exists_cyclicCoords_bijective H (p * s) hcover
  refine ⟨q, hq, ?_, ?_, cyclicBlocks_isChain D s p hs l hl hh ht q⟩
  · rw [cyclicBlocks, List.nodup_flatMap]
    constructor
    · intro i _
      exact hnd.map (fun _ _ h => mul_left_cancel h)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_range] at hi hj
      simp only [Function.onFun, List.getElem_range]
      apply List.disjoint_left.mpr
      intro a ha hb
      obtain ⟨x, hx, hxa⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, hya⟩ := List.mem_map.mp hb
      have he := hinj (a₁ := (⟨i, hi⟩, ⟨x, (hH x).mp hx⟩))
        (a₂ := (⟨j, hj⟩, ⟨y, (hH y).mp hy⟩)) (hxa.trans hya.symm)
      exact (Nat.ne_of_lt hij) (congrArg (fun u : Fin q × H => u.1.val) he)
  · intro x
    obtain ⟨⟨i, y⟩, hi⟩ := hsurj x
    exact mem_cyclicBlocks.mpr ⟨i.val, i.isLt, y.val, (hH _).mpr y.property, hi⟩

/-- The resulting ordering is a Hamiltonian walk in the undirected Cayley graph,
even when the directed allowed labels are not inverse-closed. -/
theorem exists_cyclicBlock_hamiltonian [Finite G] [DecidableEq G]
    (H : Subgroup G) (D : Set G) (s p : G) (hs : s ∈ D) (hD : 1 ∉ D)
    (l : List G) (hl : l.IsChain (fun x y => x⁻¹ * y ∈ D))
    (hh : l.head? = some 1) (ht : l.getLast? = some p)
    (hnd : l.Nodup) (hH : ∀ x : G, x ∈ l ↔ x ∈ H)
    (hcover : ∀ x : G, ∃ i : ℤ, ∃ y : H, (p * s) ^ i * (y : G) = x) :
    ∃ (q : ℕ) (a b : G) (P : (SimpleGraph.mulCayley D).Walk a b),
      P.IsHamiltonian ∧ P.support = cyclicBlocks (p * s) q l := by
  obtain ⟨q, _, hnodup, hmem, hchain⟩ :=
    exists_cyclicBlock_path H D s p hs l hl hh ht hnd hH hcover
  let L := cyclicBlocks (p * s) q l
  have hne : L ≠ [] := by
    intro he
    have := hmem (1 : G)
    change (1 : G) ∈ L at this
    simp [he] at this
  have hchain' : L.IsChain (SimpleGraph.mulCayley D).Adj := by
    apply hchain.imp
    intro x y hxy
    apply (SimpleGraph.mulCayley_adj' D x y).mpr
    refine ⟨?_, x⁻¹ * y, hxy, Or.inl (by simp)⟩
    rintro rfl
    exact hD (by simpa using hxy)
  let P := SimpleGraph.Walk.ofSupport _ hne hchain'
  have hP : P.support = L := SimpleGraph.Walk.support_ofSupport ..
  refine ⟨q, _, _, P, ?_, hP⟩
  apply (SimpleGraph.Walk.IsPath.isHamiltonian_iff _).mpr
  · intro x
    rw [hP]
    exact hmem x
  · rw [SimpleGraph.Walk.isPath_def, hP]
    exact hnodup

#print axioms coe_sup_of_permuting
#print axioms exists_cyclicCoords_bijective
#print axioms exists_cyclicBlock_path
#print axioms exists_cyclicBlock_hamiltonian

end Gillibert
