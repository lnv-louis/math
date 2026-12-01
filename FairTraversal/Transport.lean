module

public import FairTraversal.Paths

/-!
# Transport along injective homomorphisms

These lemmas move prefix paths and property (E) from a subgroup `↥H` to the ambient group along
`H.subtype`, so that the class-two theorem can be applied to a subgroup of a group that is not of
class two. They are not used by the three theorems of `Solution.lean`.
-/

@[expose] public section

namespace FairTraversal

variable {G G' : Type*} [Group G] [Group G']

theorem span_map (φ : G →* G') (cs : List G) : span (cs.map φ) = (span cs).map φ := by
  rw [span, span, MonoidHom.map_closure]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]

theorem labelCount_map (φ : G →* G') (hφ : Function.Injective φ) (T : Set G) (l : List G) :
    labelCount (φ '' T) (l.map φ) = labelCount T l := by
  classical
  unfold labelCount
  rw [← List.map_tail, List.zip_map, List.countP_map]
  refine List.countP_congr fun xy _ => ?_
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, decide_eq_true_eq, ← map_inv,
    ← map_mul, hφ.mem_set_image]

theorem IsHamList.map (φ : G →* G') (hφ : Function.Injective φ) {T : Set G} {H : Subgroup G}
    {l : List G} (h : IsHamList T H l) : IsHamList (φ '' T) (H.map φ) (l.map φ) := by
  refine ⟨?_, h.2.1.map hφ, fun x => ?_, ?_⟩
  · rw [List.head?_map, h.1, Option.map_some, map_one]
  · simp only [List.mem_map, Subgroup.mem_map]
    exact exists_congr fun y => and_congr_left fun _ => h.2.2.1 y
  · refine List.isChain_map_of_isChain (R := fun x y => x⁻¹ * y ∈ T ∨ y⁻¹ * x ∈ T) _ ?_ h.2.2.2
    intro x y hxy
    rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
    exact hxy.imp (Set.mem_image_of_mem _) (Set.mem_image_of_mem _)

theorem PrefixPath.map (φ : G →* G') (hφ : Function.Injective φ) {cs l : List G}
    (h : PrefixPath cs l) : PrefixPath (cs.map φ) (l.map φ) := by
  have hset : ∀ ds : List G, {c | c ∈ ds.map φ} = φ '' {c | c ∈ ds} := by
    intro ds
    ext c
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hset, span_map]
    exact h.1.map φ hφ
  · rw [List.length_map] at hj
    rw [← List.map_take, hset, labelCount_map φ hφ, span_map, span_map,
      Subgroup.relIndex_map_map_of_injective _ _ hφ, Subgroup.card_map_of_injective hφ]
    exact h.2 j hj

theorem EndpointProperty.map (φ : G →* G') (hφ : Function.Injective φ) {p : ℕ} {cs : List G}
    (h : EndpointProperty p cs) : EndpointProperty p (cs.map φ) := by
  intro f hadd hne
  have hmem : ∀ x ∈ span cs, φ x ∈ span (cs.map φ) := fun x hx => by
    rw [span_map]
    exact Subgroup.mem_map_of_mem φ hx
  obtain ⟨l, hl, hf⟩ := h (fun x => f (φ x))
    (fun x hx y hy => by
      simp only [map_mul]
      exact hadd _ (hmem x hx) _ (hmem y hy))
    (by
      obtain ⟨x, hx, hfx⟩ := hne
      rw [span_map] at hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
      exact ⟨y, hy, hfx⟩)
  refine ⟨l.map φ, hl.map φ hφ, ?_⟩
  rw [← map_one φ, List.getLastD_map]
  exact hf

end FairTraversal
