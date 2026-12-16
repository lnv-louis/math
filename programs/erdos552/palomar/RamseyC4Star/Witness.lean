module

public import RamseyC4Star.Basic

public section

/-!
# Lower bound: a `C₄`-free 10-regular graph on 112 vertices

`witnessNbrs` lists the neighbours of each vertex `0, …, 111` of the graph in
`programs/erdos552/values/witness112.edges` of `lnv-louis/math`. It was found by a SAT
search with a prescribed cyclic symmetry of order 28. Its complement has maximum degree
`111 - 10 = 101`, so it contains no `K_{1,102}`. With `C₄`-freeness this shows that
`R(C₄, K_{1,102}) > 112`.

Every finite fact about the table is checked by the kernel (`decide +kernel`).
-/

namespace Erdos552

open SimpleGraph

/-- Neighbour lists of the witness graph on vertices `0, …, 111`. -/
def witnessNbrs : List (List ℕ) :=
[
  [28, 33, 36, 55, 56, 60, 71, 84, 100, 110],
  [28, 29, 34, 37, 57, 61, 72, 85, 101, 111],
  [29, 30, 35, 38, 58, 62, 73, 84, 86, 102],
  [30, 31, 36, 39, 59, 63, 74, 85, 87, 103],
  [31, 32, 37, 40, 60, 64, 75, 86, 88, 104],
  [32, 33, 38, 41, 61, 65, 76, 87, 89, 105],
  [33, 34, 39, 42, 62, 66, 77, 88, 90, 106],
  [34, 35, 40, 43, 63, 67, 78, 89, 91, 107],
  [35, 36, 41, 44, 64, 68, 79, 90, 92, 108],
  [36, 37, 42, 45, 65, 69, 80, 91, 93, 109],
  [37, 38, 43, 46, 66, 70, 81, 92, 94, 110],
  [38, 39, 44, 47, 67, 71, 82, 93, 95, 111],
  [39, 40, 45, 48, 68, 72, 83, 84, 94, 96],
  [40, 41, 46, 49, 56, 69, 73, 85, 95, 97],
  [41, 42, 47, 50, 57, 70, 74, 86, 96, 98],
  [42, 43, 48, 51, 58, 71, 75, 87, 97, 99],
  [43, 44, 49, 52, 59, 72, 76, 88, 98, 100],
  [44, 45, 50, 53, 60, 73, 77, 89, 99, 101],
  [45, 46, 51, 54, 61, 74, 78, 90, 100, 102],
  [46, 47, 52, 55, 62, 75, 79, 91, 101, 103],
  [28, 47, 48, 53, 63, 76, 80, 92, 102, 104],
  [29, 48, 49, 54, 64, 77, 81, 93, 103, 105],
  [30, 49, 50, 55, 65, 78, 82, 94, 104, 106],
  [28, 31, 50, 51, 66, 79, 83, 95, 105, 107],
  [29, 32, 51, 52, 56, 67, 80, 96, 106, 108],
  [30, 33, 52, 53, 57, 68, 81, 97, 107, 109],
  [31, 34, 53, 54, 58, 69, 82, 98, 108, 110],
  [32, 35, 54, 55, 59, 70, 83, 99, 109, 111],
  [0, 1, 20, 23, 56, 58, 74, 94, 105, 109],
  [1, 2, 21, 24, 57, 59, 75, 95, 106, 110],
  [2, 3, 22, 25, 58, 60, 76, 96, 107, 111],
  [3, 4, 23, 26, 59, 61, 77, 84, 97, 108],
  [4, 5, 24, 27, 60, 62, 78, 85, 98, 109],
  [0, 5, 6, 25, 61, 63, 79, 86, 99, 110],
  [1, 6, 7, 26, 62, 64, 80, 87, 100, 111],
  [2, 7, 8, 27, 63, 65, 81, 84, 88, 101],
  [0, 3, 8, 9, 64, 66, 82, 85, 89, 102],
  [1, 4, 9, 10, 65, 67, 83, 86, 90, 103],
  [2, 5, 10, 11, 56, 66, 68, 87, 91, 104],
  [3, 6, 11, 12, 57, 67, 69, 88, 92, 105],
  [4, 7, 12, 13, 58, 68, 70, 89, 93, 106],
  [5, 8, 13, 14, 59, 69, 71, 90, 94, 107],
  [6, 9, 14, 15, 60, 70, 72, 91, 95, 108],
  [7, 10, 15, 16, 61, 71, 73, 92, 96, 109],
  [8, 11, 16, 17, 62, 72, 74, 93, 97, 110],
  [9, 12, 17, 18, 63, 73, 75, 94, 98, 111],
  [10, 13, 18, 19, 64, 74, 76, 84, 95, 99],
  [11, 14, 19, 20, 65, 75, 77, 85, 96, 100],
  [12, 15, 20, 21, 66, 76, 78, 86, 97, 101],
  [13, 16, 21, 22, 67, 77, 79, 87, 98, 102],
  [14, 17, 22, 23, 68, 78, 80, 88, 99, 103],
  [15, 18, 23, 24, 69, 79, 81, 89, 100, 104],
  [16, 19, 24, 25, 70, 80, 82, 90, 101, 105],
  [17, 20, 25, 26, 71, 81, 83, 91, 102, 106],
  [18, 21, 26, 27, 56, 72, 82, 92, 103, 107],
  [0, 19, 22, 27, 57, 73, 83, 93, 104, 108],
  [0, 13, 24, 28, 38, 54, 88, 91, 96, 97],
  [1, 14, 25, 29, 39, 55, 89, 92, 97, 98],
  [2, 15, 26, 28, 30, 40, 90, 93, 98, 99],
  [3, 16, 27, 29, 31, 41, 91, 94, 99, 100],
  [0, 4, 17, 30, 32, 42, 92, 95, 100, 101],
  [1, 5, 18, 31, 33, 43, 93, 96, 101, 102],
  [2, 6, 19, 32, 34, 44, 94, 97, 102, 103],
  [3, 7, 20, 33, 35, 45, 95, 98, 103, 104],
  [4, 8, 21, 34, 36, 46, 96, 99, 104, 105],
  [5, 9, 22, 35, 37, 47, 97, 100, 105, 106],
  [6, 10, 23, 36, 38, 48, 98, 101, 106, 107],
  [7, 11, 24, 37, 39, 49, 99, 102, 107, 108],
  [8, 12, 25, 38, 40, 50, 100, 103, 108, 109],
  [9, 13, 26, 39, 41, 51, 101, 104, 109, 110],
  [10, 14, 27, 40, 42, 52, 102, 105, 110, 111],
  [0, 11, 15, 41, 43, 53, 84, 103, 106, 111],
  [1, 12, 16, 42, 44, 54, 84, 85, 104, 107],
  [2, 13, 17, 43, 45, 55, 85, 86, 105, 108],
  [3, 14, 18, 28, 44, 46, 86, 87, 106, 109],
  [4, 15, 19, 29, 45, 47, 87, 88, 107, 110],
  [5, 16, 20, 30, 46, 48, 88, 89, 108, 111],
  [6, 17, 21, 31, 47, 49, 84, 89, 90, 109],
  [7, 18, 22, 32, 48, 50, 85, 90, 91, 110],
  [8, 19, 23, 33, 49, 51, 86, 91, 92, 111],
  [9, 20, 24, 34, 50, 52, 84, 87, 92, 93],
  [10, 21, 25, 35, 51, 53, 85, 88, 93, 94],
  [11, 22, 26, 36, 52, 54, 86, 89, 94, 95],
  [12, 23, 27, 37, 53, 55, 87, 90, 95, 96],
  [0, 2, 12, 31, 35, 46, 71, 72, 77, 80],
  [1, 3, 13, 32, 36, 47, 72, 73, 78, 81],
  [2, 4, 14, 33, 37, 48, 73, 74, 79, 82],
  [3, 5, 15, 34, 38, 49, 74, 75, 80, 83],
  [4, 6, 16, 35, 39, 50, 56, 75, 76, 81],
  [5, 7, 17, 36, 40, 51, 57, 76, 77, 82],
  [6, 8, 18, 37, 41, 52, 58, 77, 78, 83],
  [7, 9, 19, 38, 42, 53, 56, 59, 78, 79],
  [8, 10, 20, 39, 43, 54, 57, 60, 79, 80],
  [9, 11, 21, 40, 44, 55, 58, 61, 80, 81],
  [10, 12, 22, 28, 41, 45, 59, 62, 81, 82],
  [11, 13, 23, 29, 42, 46, 60, 63, 82, 83],
  [12, 14, 24, 30, 43, 47, 56, 61, 64, 83],
  [13, 15, 25, 31, 44, 48, 56, 57, 62, 65],
  [14, 16, 26, 32, 45, 49, 57, 58, 63, 66],
  [15, 17, 27, 33, 46, 50, 58, 59, 64, 67],
  [0, 16, 18, 34, 47, 51, 59, 60, 65, 68],
  [1, 17, 19, 35, 48, 52, 60, 61, 66, 69],
  [2, 18, 20, 36, 49, 53, 61, 62, 67, 70],
  [3, 19, 21, 37, 50, 54, 62, 63, 68, 71],
  [4, 20, 22, 38, 51, 55, 63, 64, 69, 72],
  [5, 21, 23, 28, 39, 52, 64, 65, 70, 73],
  [6, 22, 24, 29, 40, 53, 65, 66, 71, 74],
  [7, 23, 25, 30, 41, 54, 66, 67, 72, 75],
  [8, 24, 26, 31, 42, 55, 67, 68, 73, 76],
  [9, 25, 27, 28, 32, 43, 68, 69, 74, 77],
  [0, 10, 26, 29, 33, 44, 69, 70, 75, 78],
  [1, 11, 27, 30, 34, 45, 70, 71, 76, 79]]

/-- The neighbours of vertex `a`. -/
def nb (a : ℕ) : List ℕ := witnessNbrs.getD a []

theorem nb_symm : ∀ a b : Fin 112, b.val ∈ nb a.val → a.val ∈ nb b.val := by
  decide +kernel

theorem nb_irrefl : ∀ a : Fin 112, a.val ∉ nb a.val := by
  decide +kernel

/-- Each list has 10 distinct entries, all below 112. -/
theorem nb_shape : ∀ a : Fin 112,
    (nb a.val).Nodup ∧ (nb a.val).length = 10 ∧ ∀ x ∈ nb a.val, x < 112 := by
  decide +kernel

/-- Two distinct neighbours `x`, `y` of `a` have no common neighbour other than `a`. -/
theorem nb_codegree : ∀ a : Fin 112, ∀ x ∈ nb a.val, ∀ y ∈ nb a.val, x ≠ y →
    ∀ b ∈ nb x, b ∈ nb y → b = a.val := by
  decide +kernel

/-- The witness graph on `Fin 112`. -/
def witness : SimpleGraph (Fin 112) where
  Adj a b := b.val ∈ nb a.val
  symm := ⟨by intro a b h; exact nb_symm a b h⟩
  loopless := ⟨by intro a h; exact nb_irrefl a h⟩

instance : DecidableRel witness.Adj := fun a b =>
  inferInstanceAs (Decidable (b.val ∈ nb a.val))

theorem witness_adj {a b : Fin 112} : witness.Adj a b ↔ b.val ∈ nb a.val := Iff.rfl

theorem witness_not_cycle4 : ¬ (cycleGraph 4).IsContained witness := by
  intro h
  obtain ⟨u, w, a, b, huw, hab, hua, hwa, hub, hwb⟩ := two_common_of_cycle4 h
  rw [witness_adj] at hua hub
  have haw : w.val ∈ nb a.val := witness_adj.mp hwa.symm
  have hbw : w.val ∈ nb b.val := witness_adj.mp hwb.symm
  have hne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  exact huw (Fin.ext (nb_codegree u a.val hua b.val hub hne w.val haw hbw)).symm

theorem witness_degree (v : Fin 112) : 10 ≤ witness.degree v := by
  obtain ⟨hnd, hlen, hlt⟩ := nb_shape v
  have hcard : (nb v.val).toFinset.card = 10 := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
  rw [← hcard, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun n => (⟨n % 112, Nat.mod_lt _ (by decide)⟩ : Fin 112))
    ?_ ?_
  · intro n hn
    have hn' : n ∈ nb v.val := List.mem_toFinset.mp hn
    rw [Finset.mem_coe, mem_neighborFinset, witness_adj]
    simpa [Nat.mod_eq_of_lt (hlt n hn')] using hn'
  · intro n₁ hn₁ n₂ hn₂ e
    have h₁ := hlt n₁ (List.mem_toFinset.mp hn₁)
    have h₂ := hlt n₂ (List.mem_toFinset.mp hn₂)
    have := congrArg Fin.val e
    simp only [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at this
    exact this

theorem witness_compl_no_star : ¬ (completeBipartiteGraph Unit (Fin 102)).IsContained witnessᶜ := by
  rw [star_contained_iff_degree]
  rintro ⟨v, hv⟩
  rw [degree_compl, Fintype.card_fin] at hv
  have := witness_degree v
  omega

end Erdos552
