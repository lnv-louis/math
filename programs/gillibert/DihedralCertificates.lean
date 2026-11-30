import DihedralTraversal

/-!
# Exact certificates for dihedral Cayley graphs
-/

namespace Gillibert

open DihedralGroup SimpleGraph

abbrev Vertex := DihedralGroup 12

def vertex (i : Nat) : Vertex :=
  if i < 12 then r (i : ZMod 12) else sr (-(i : ZMod 12))

def decodeVertices (s : String) : List Vertex :=
  s.toList.map fun c => vertex (c.toNat - 'A'.toNat)

structure DihedralCertificate where
  generators : List Vertex
  paths : List (ℕ × List Vertex)
  multiplicity : ℕ

namespace DihedralCertificate

def allowed (generators : List Vertex) (g : Vertex) : Prop :=
  g ∈ generators ∨ g⁻¹ ∈ generators
deriving instance Decidable for allowed

private def pathOK (generators : List Vertex) (path : List Vertex) : Prop :=
  path.length = 24 ∧ path.Nodup ∧ path.IsChain (fun x y =>
    x ≠ y ∧ allowed generators (x⁻¹ * y))
deriving instance Decidable for pathOK

private def stepCount (g x y : Vertex) : ℕ :=
  (if x⁻¹ * y = g then 1 else 0) + (if y⁻¹ * x = g then 1 else 0)

private def pathCount (g : Vertex) (path : List Vertex) : ℕ :=
  (List.zipWith (stepCount g) path path.tail).sum

private def total (c : DihedralCertificate) (g : Vertex) : ℕ :=
  (c.paths.map fun p => p.1 * pathCount g p.2).sum

def Valid (c : DihedralCertificate) : Prop :=
  0 < c.multiplicity ∧ (∃ p ∈ c.paths, 0 < p.1) ∧
    (∀ p ∈ c.paths, pathOK c.generators p.2) ∧
    (∀ g ∈ c.generators, c.total g = c.multiplicity)

def check (c : DihedralCertificate) : Bool :=
  decide (0 < c.multiplicity) && c.paths.any (fun p => decide (0 < p.1)) &&
    c.paths.all (fun p => decide (pathOK c.generators p.2)) &&
    c.generators.all (fun g => c.total g == c.multiplicity)

theorem valid_of_check (c : DihedralCertificate) (h : c.check = true) : c.Valid := by
  simpa [check, Valid, Bool.and_assoc, List.all_eq_true, List.any_eq_true] using h

def toGraph (c : DihedralCertificate) : SimpleGraph Vertex :=
  mulCayley {g | g ∈ c.generators}

private noncomputable def pathOrder (c : DihedralCertificate) (p : List Vertex)
    (h : pathOK c.generators p) : HamiltonOrder c.toGraph 23 where
  order := Equiv.ofBijective (fun i : Fin 24 => p.get (Fin.cast h.1.symm i)) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [DihedralGroup.card]⟩
    exact h.2.1.injective_get.comp (Fin.cast_injective _)
  step := by
    intro i
    have hchain := List.isChain_iff_getElem.mp h.2.2
    have hi : i.val + 1 < p.length := by
      rw [h.1]
      have := i.isLt
      omega
    simpa only [toGraph, mulCayley_adj, Equiv.ofBijective_apply, List.get_eq_getElem,
      Fin.val_cast, Fin.val_castSucc, Fin.val_succ, Set.mem_ofPred_eq, allowed, mul_inv_rev,
      inv_inv] using hchain i.val hi

private theorem generatorCount_pathOrder (c : DihedralCertificate) (p : List Vertex)
    (h : pathOK c.generators p) (g : Vertex) :
    generatorCount (pathOrder c p h) g = pathCount g p := by
  unfold generatorCount pathCount
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [h.1]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_zipWith, List.getElem_tail]
    rfl

private theorem total_inv (c : DihedralCertificate) (g : Vertex) :
    c.total g⁻¹ = c.total g := by
  have h : stepCount g⁻¹ = stepCount g := by
    funext x y
    unfold stepCount
    have ha : (x⁻¹ * y = g⁻¹) ↔ (y⁻¹ * x = g) := by
      rw [← inv_eq_iff_eq_inv, mul_inv_rev, inv_inv]
    have hb : (y⁻¹ * x = g⁻¹) ↔ (x⁻¹ * y = g) := by
      rw [← inv_eq_iff_eq_inv, mul_inv_rev, inv_inv]
    simp only [ha, hb, add_comm]
  simp [total, pathCount, h]

theorem fair_of_certificate (c : DihedralCertificate) (h : c.Valid) :
    FairTraversal c.toGraph := by
  let I := Σ i : Fin c.paths.length, Fin (c.paths[i]).1
  have : Nonempty I := by
    obtain ⟨p, hp, hp₀⟩ := h.2.1
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
    exact ⟨⟨i, ⟨0, hp₀⟩⟩⟩
  let P (i : I) := pathOrder c (c.paths[i.1]).2 (h.2.2.1 _ (List.getElem_mem _))
  apply fair_cayley_of_orders P c.multiplicity h.1
  intro g _ hg
  have htotal : c.total g = c.multiplicity := by
    rcases hg with hg | hg
    · exact h.2.2.2 _ hg
    · rw [← total_inv]
      exact h.2.2.2 _ hg
  rw [← htotal, Fintype.sum_sigma]
  simp only [P, generatorCount_pathOrder, total, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ _ : Fin (c.paths[i]).1, pathCount g (c.paths[i]).2) = _
  simp

theorem fair_of_certificates (cases : List DihedralCertificate)
    (h : cases.all check = true) :
    ∀ c ∈ cases, FairTraversal c.toGraph :=
  fun c hc => fair_of_certificate c (valid_of_check c (List.all_eq_true.mp h c hc))

end DihedralCertificate

#print axioms DihedralCertificate.fair_of_certificate

end Gillibert
