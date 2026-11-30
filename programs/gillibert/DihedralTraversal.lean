import Mathlib
import MixedGenerators
import ReflectionPairs

/-!
# Fair Hamiltonian traversals in dihedral Cayley graphs
-/

namespace Gillibert

open SimpleGraph Finset
open scoped BigOperators

def FairTraversal {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
    ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
      ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

section Orders

variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

structure HamiltonOrder (G : SimpleGraph V) (t : ℕ) where
  order : Fin (t + 1) ≃ V
  step : ∀ i : Fin t, G.Adj (order i.castSucc) (order i.succ)

namespace HamiltonOrder

def vertices (P : HamiltonOrder G t) : List V := List.ofFn P.order

theorem vertices_ne_nil (P : HamiltonOrder G t) : P.vertices ≠ [] := by
  simp [vertices]

theorem vertices_chain (P : HamiltonOrder G t) : P.vertices.IsChain G.Adj := by
  rw [vertices, List.isChain_ofFn]
  intro i hi
  exact P.step ⟨i, by omega⟩

def walk (P : HamiltonOrder G t) :
    G.Walk (P.vertices.head P.vertices_ne_nil) (P.vertices.getLast P.vertices_ne_nil) :=
  Walk.ofSupport _ _ P.vertices_chain

@[simp] theorem support_walk (P : HamiltonOrder G t) : P.walk.support = P.vertices :=
  Walk.support_ofSupport ..

theorem hamiltonian [DecidableEq V] (P : HamiltonOrder G t) : P.walk.IsHamiltonian := by
  apply (Walk.IsPath.isHamiltonian_iff _).2
  · intro v
    rw [support_walk, vertices, List.mem_ofFn]
    exact P.order.surjective v
  · rw [Walk.isPath_def, support_walk, vertices, List.nodup_ofFn]
    exact P.order.injective

def edge (P : HamiltonOrder G t) (i : Fin t) : Sym2 V :=
  s(P.order i.castSucc, P.order i.succ)

theorem length_walk (P : HamiltonOrder G t) : P.walk.length = t := by
  have h := P.walk.length_support
  have hs : P.walk.support.length = t + 1 :=
    (congrArg List.length P.support_walk).trans List.length_ofFn
  omega

theorem getVert_walk (P : HamiltonOrder G t) (i : Fin (t + 1)) :
    P.walk.getVert i.val = P.order i := by
  have hi : i.val ≤ P.walk.length := by rw [P.length_walk]; omega
  rw [P.walk.getVert_eq_support_getElem hi]
  have h : P.walk.support[i.val]? = some (P.order i) := by
    rw [P.support_walk, vertices, List.getElem?_ofFn, dif_pos i.isLt]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h)

theorem edges_walk (P : HamiltonOrder G t) : P.walk.edges = List.ofFn P.edge := by
  apply List.ext_getElem
  · simp [P.length_walk]
  · intro i hi hj
    have h : i < t := by simpa [P.length_walk] using hi
    rw [Walk.getElem_edges, List.getElem_ofFn]
    exact congrArg₂ (fun x y => s(x, y))
      (P.getVert_walk ⟨i, by omega⟩) (P.getVert_walk ⟨i + 1, by omega⟩)

theorem edge_injective (P : HamiltonOrder G t) : Function.Injective P.edge := by
  classical
  have h := P.hamiltonian.isPath.isTrail.edges_nodup
  rwa [edges_walk, List.nodup_ofFn] at h

end HamiltonOrder

theorem fair_of_family [DecidableEq V] {I : Type*} [Fintype I] [Nonempty I]
    (a b : I → V) (P : ∀ i, G.Walk (a i) (b i))
    (hP : ∀ i, (P i).IsHamiltonian) (k : ℕ) (hk : 0 < k)
    (h : ∀ e ∈ G.edgeSet, (∑ i, if e ∈ (P i).edges then 1 else 0) = k) :
    FairTraversal G := by
  classical
  let f := (Fintype.equivFin I).symm
  refine ⟨_, k, Fintype.card_pos, hk, a ∘ f, b ∘ f, fun i => P (f i),
    fun i => hP (f i), ?_⟩
  intro e he
  calc
    _ = ∑ i, (if e ∈ (P (f i)).edges then 1 else 0) := by simp
    _ = k := (Equiv.sum_comp f (fun i => if e ∈ (P i).edges then 1 else 0)).trans (h e he)

end Orders

section Cayley

variable {M : Type*} [Group M] [Fintype M] [DecidableEq M]
variable {S : Set M} {t : ℕ}

def leftTranslation (S : Set M) (x : M) : mulCayley S ≃g mulCayley S where
  toEquiv := Equiv.mulLeft x
  map_rel_iff' := by intro a b; exact mulCayley_adj_mul_iff_right

def generatorCount (P : HamiltonOrder (mulCayley S) t) (g : M) : ℕ :=
  ∑ i : Fin t, (
    (if (P.order i.castSucc)⁻¹ * P.order i.succ = g then 1 else 0) +
    (if (P.order i.succ)⁻¹ * P.order i.castSucc = g then 1 else 0))

private theorem sum_indicator_injective {I : Type*} [Fintype I] {X : Type*}
    [DecidableEq X] (f : I → X) (hf : Function.Injective f) (a : X) :
    (∑ i, (if f i = a then 1 else 0 : ℕ)) = if ∃ i, f i = a then 1 else 0 := by
  classical
  by_cases h : ∃ i, f i = a
  · obtain ⟨i, hi⟩ := h
    rw [if_pos ⟨i, hi⟩, Finset.sum_eq_single i, if_pos hi]
    · intro j _ hj
      exact if_neg (fun hj' => hj (hf (hj'.trans hi.symm)))
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun i _ => if_neg fun hi => h ⟨i, hi⟩

private theorem sum_translates_edge (a b : M) (hab : a ≠ b) (u g : M) :
    (∑ x : M, (if s(x * a, x * b) = s(u, u * g) then 1 else 0 : ℕ)) =
    (if a⁻¹ * b = g then 1 else 0) + (if b⁻¹ * a = g then 1 else 0) := by
  have h (x : M) :
      s(x * a, x * b) = s(u, u * g) ↔
        (x = u * a⁻¹ ∧ a⁻¹ * b = g) ∨ (x = u * b⁻¹ ∧ b⁻¹ * a = g) := by
    rw [Sym2.mk_eq_mk_iff (p := (x * a, x * b)) (q := (u, u * g))]
    simp only [Prod.mk.injEq, Prod.swap_prod_mk]
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨h₂, h₁⟩)
      · have hx : x = u * a⁻¹ := eq_mul_inv_of_mul_eq h₁
        exact Or.inl ⟨hx, by simpa [hx, mul_assoc] using h₂⟩
      · have hx : x = u * b⁻¹ := eq_mul_inv_of_mul_eq h₁
        exact Or.inr ⟨hx, by simpa [hx, mul_assoc] using h₂⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact Or.inl ⟨by simp, by simp [mul_assoc, h]⟩
      · exact Or.inr ⟨by simp [mul_assoc, h], by simp⟩
  simp_rw [h]
  have hne : u * a⁻¹ ≠ u * b⁻¹ := by simpa using hab
  have hs (x : M) :
      (if (x = u * a⁻¹ ∧ a⁻¹ * b = g) ∨ (x = u * b⁻¹ ∧ b⁻¹ * a = g) then 1 else 0 : ℕ) =
      (if x = u * a⁻¹ then (if a⁻¹ * b = g then 1 else 0) else 0) +
      (if x = u * b⁻¹ then (if b⁻¹ * a = g then 1 else 0) else 0) := by
    by_cases ha : x = u * a⁻¹ <;> by_cases hb : x = u * b⁻¹ <;>
      simp_all
  simp [hs, Finset.sum_add_distrib]

private theorem sum_translates_walk (P : HamiltonOrder (mulCayley S) t) (u g : M) :
    (∑ x : M, (if s(u, u * g) ∈ (P.walk.map (leftTranslation S x).toHom).edges
      then 1 else 0 : ℕ)) = generatorCount P g := by
  classical
  have h (x : M) :
      (if s(u, u * g) ∈ (P.walk.map (leftTranslation S x).toHom).edges
        then 1 else 0 : ℕ) =
      ∑ i : Fin t, if s(x * P.order i.castSucc, x * P.order i.succ) = s(u, u * g)
        then 1 else 0 := by
    rw [Walk.edges_map, P.edges_walk, List.map_ofFn]
    simp only [List.mem_ofFn]
    symm
    convert sum_indicator_injective (Sym2.map (leftTranslation S x).toHom ∘ P.edge)
      ((Sym2.map.injective (Equiv.mulLeft x).injective).comp P.edge_injective)
      (s(u, u * g)) using 1 <;> first | rfl | simp only [ite_eq_ite]
  simp_rw [h]
  rw [Finset.sum_comm]
  unfold generatorCount
  apply Finset.sum_congr rfl
  intro i _
  exact sum_translates_edge _ _ (P.step i).ne u g

theorem fair_cayley_of_orders {I : Type*} [Fintype I] [Nonempty I]
    (P : I → HamiltonOrder (mulCayley S) t) (k : ℕ) (hk : 0 < k)
    (h : ∀ g ≠ (1 : M), g ∈ S ∨ g⁻¹ ∈ S → (∑ i, generatorCount (P i) g) = k) :
    FairTraversal (mulCayley S) := by
  classical
  let path (ix : I × M) := (P ix.1).walk.map (leftTranslation S ix.2).toHom
  apply fair_of_family _ _ path (fun ix =>
    (P ix.1).hamiltonian.map _ (leftTranslation S ix.2).toEquiv.bijective) k hk
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
  change (∑ ix : I × M, (if s(u, v) ∈ (path ix).edges then 1 else 0)) = k
  rw [Fintype.sum_prod_type]
  let g := u⁻¹ * v
  have hv : u * g = v := by simp [g]
  rw [← hv]
  simp_rw [path, sum_translates_walk]
  rw [mem_edgeSet, mulCayley_adj] at he
  apply h g
  · intro h1
    exact he.1 (by simp [← hv, h1])
  · simpa [g] using he.2

theorem fair_cayley_mix {I : Type*} [Fintype I] [Nonempty I]
    (P Q : I → HamiltonOrder (mulCayley S) t) (u v k : ℕ) (huv : 0 < u + v)
    (hk : 0 < k)
    (h : ∀ g ≠ (1 : M), g ∈ S ∨ g⁻¹ ∈ S →
      u * (∑ i, generatorCount (P i) g) + v * (∑ i, generatorCount (Q i) g) = k) :
    FairTraversal (mulCayley S) := by
  let J := (I × Fin u) ⊕ (I × Fin v)
  have : Nonempty J := by
    have hi : Nonempty I := inferInstance
    obtain ⟨i⟩ := hi
    by_cases hu : 0 < u
    · exact ⟨Sum.inl (i, ⟨0, hu⟩)⟩
    · exact ⟨Sum.inr (i, ⟨0, by omega⟩)⟩
  let walks : J → HamiltonOrder (mulCayley S) t :=
    Sum.elim (P ∘ Prod.fst) (Q ∘ Prod.fst)
  apply fair_cayley_of_orders walks k hk
  intro g hg hs
  rw [show (∑ i : J, generatorCount (walks i) g) =
      (∑ i : I × Fin u, generatorCount (P i.1) g) +
        (∑ i : I × Fin v, generatorCount (Q i.1) g) from Fintype.sum_sum_type _]
  simpa [Fintype.sum_prod_type, ← Finset.mul_sum]
    using h g hg hs

end Cayley

section Dihedral

open DihedralGroup

variable {n : ℕ}

private def zIndex [NeZero n] : Fin n ≃ ZMod n where
  toFun i := i.val
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv := ZMod.natCast_zmod_val

private def coordinates : ZMod n × Bool ≃ DihedralGroup n where
  toFun v := if v.2 then sr (-v.1) else r v.1
  invFun
    | r x => (x, false)
    | sr x => (-x, true)
  left_inv := by rintro ⟨x, b⟩; cases b <;> simp
  right_inv := by rintro (x | x) <;> simp

private theorem coordinate_rot (x d : ZMod n) (b : Bool) :
    (coordinates (x, b))⁻¹ * coordinates (x + d, b) =
      if b then r (-d) else r d := by
  cases b <;> simp [coordinates]

private theorem coordinate_ref (x a : ZMod n) :
    (coordinates (x, false))⁻¹ * coordinates (x + a, true) = sr (-a) := by
  simp [coordinates]

variable [NeZero n]

private def rowIndex (hn : 2 ≤ n) : Fin (2 * n - 1 + 1) ≃ ZMod n × Bool :=
  (finCongr (by omega)).trans
    ((finProdFinEquiv (m := 2) (n := n)).symm.trans
      ((Equiv.prodComm _ _).trans (Equiv.prodCongr zIndex finTwoEquiv)))

private def colIndex (hn : 2 ≤ n) : Fin (2 * n - 1 + 1) ≃ ZMod n × Bool :=
  (finCongr (by omega)).trans
    ((finProdFinEquiv (m := n) (n := 2)).symm.trans (Equiv.prodCongr zIndex finTwoEquiv))

private theorem rowIndex_apply (hn : 2 ≤ n) (i : Fin (2 * n - 1 + 1)) :
    rowIndex hn i = (↑(i.val % n), decide (n ≤ i.val)) := by
  have hi := i.isLt
  have hn' : 0 < n := by omega
  have hdiv : (i.val / n = 1) ↔ n ≤ i.val := by
    have hb : i.val / n < 2 := (Nat.div_lt_iff_lt_mul hn').mpr (by omega)
    have hd : 1 ≤ i.val / n ↔ n ≤ i.val := by
      simpa using (Nat.le_div_iff_mul_le hn' (x := 1) (y := i.val))
    omega
  simp [rowIndex, Equiv.prodCongr, finProdFinEquiv, zIndex, finTwoEquiv]
  have hb : (Fin.cast (by omega) i : Fin (2 * n)).divNat = 1 ↔ n ≤ i.val := by
    rw [Fin.ext_iff]
    exact hdiv
  by_cases h : n ≤ i.val
  · simp [h, hb.mpr h]
  · simp [h, mt hb.mp h]

private theorem colIndex_apply (hn : 2 ≤ n) (i : Fin (2 * n - 1 + 1)) :
    colIndex hn i = (↑(i.val / 2), decide (i.val % 2 = 1)) := by
  simp [colIndex, Equiv.prodCongr, finProdFinEquiv, zIndex, finTwoEquiv]
  have hb : (Fin.cast (by omega) i : Fin (n * 2)).modNat = 1 ↔ i.val % 2 = 1 := by
    rw [Fin.ext_iff]
    rfl
  by_cases h : i.val % 2 = 1
  · simp [h, hb.mpr h]
  · simp [h, mt hb.mp h]

private theorem rowIndex_step (hn : 2 ≤ n) (i : Fin (2 * n - 1)) :
    (i.val + 1 = n ∧ rowIndex hn i.castSucc = (-1, false) ∧
        rowIndex hn i.succ = (0, true)) ∨
      (i.val + 1 ≠ n ∧ ∃ x b, rowIndex hn i.castSucc = (x, b) ∧
        rowIndex hn i.succ = (x + 1, b)) := by
  rw [rowIndex_apply, rowIndex_apply]
  simp only [Fin.val_castSucc, Fin.val_succ]
  have h := i.isLt
  by_cases he : i.val + 1 = n
  · left
    have hz : (i.val : ZMod n) = -1 := by
      have hcast := congrArg (fun m : ℕ => (m : ZMod n)) he
      simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at hcast
      exact eq_neg_of_add_eq_zero_left hcast
    simp [he, Nat.mod_eq_of_lt (show i.val < n by omega), hz,
      show ¬ n ≤ i.val by omega]
  · right
    refine ⟨he, _, _, rfl, ?_⟩
    have hbool : (n ≤ i.val + 1) = (n ≤ i.val) := propext (by omega)
    simp only [hbool, Prod.mk.injEq, and_true]
    simp [ZMod.natCast_mod, Nat.cast_add]

private theorem colIndex_step (hn : 2 ≤ n) (i : Fin (2 * n - 1)) :
    (i.val % 2 = 0 ∧ ∃ x, colIndex hn i.castSucc = (x, false) ∧
        colIndex hn i.succ = (x, true)) ∨
      (i.val % 2 = 1 ∧ ∃ x : ZMod n, x.val + 1 < n ∧
        colIndex hn i.castSucc = (x, true) ∧ colIndex hn i.succ = (x + 1, false)) := by
  rw [colIndex_apply, colIndex_apply]
  simp only [Fin.val_castSucc, Fin.val_succ]
  have hi := i.isLt
  by_cases he : i.val % 2 = 0
  · left
    have hmod : (i.val + 1) % 2 = 1 := by omega
    have hdiv : (i.val + 1) / 2 = i.val / 2 := by omega
    exact ⟨he, ↑(i.val / 2), by simp [he], by simp [hmod, hdiv]⟩
  · right
    have hmod : (i.val + 1) % 2 = 0 := by omega
    have hdiv : (i.val + 1) / 2 = i.val / 2 + 1 := by omega
    have hval : i.val / 2 + 1 < n := by omega
    exact ⟨by omega, ↑(i.val / 2), by rwa [ZMod.val_natCast_of_lt (show i.val / 2 < n by omega)],
      by simp [show i.val % 2 = 1 by omega], by simp [hmod, hdiv, Nat.cast_add]⟩

private def Allowed (S : Set (DihedralGroup n)) (g : DihedralGroup n) : Prop :=
  g ≠ 1 ∧ (g ∈ S ∨ g⁻¹ ∈ S)

omit [NeZero n] in
private theorem allowed_inv {S : Set (DihedralGroup n)} {g : DihedralGroup n} :
    Allowed S g⁻¹ ↔ Allowed S g := by
  simp [Allowed, or_comm]

private def Weight (g c : DihedralGroup n) : ℕ :=
  (if c = g then 1 else 0) + (if c⁻¹ = g then 1 else 0)

omit [NeZero n] in
private theorem weight_inv (g c : DihedralGroup n) : Weight g c⁻¹ = Weight g c := by
  simp [Weight, add_comm]

omit [NeZero n] in
private theorem reverse_diff (x y : DihedralGroup n) : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by
  simp

omit [NeZero n] in
private theorem coord_rot_diff (x d : ZMod n) (b : Bool) :
    (coordinates (x, b))⁻¹ * coordinates (x + d, b) = r d ∨
    (coordinates (x, b))⁻¹ * coordinates (x + d, b) = (r d)⁻¹ := by
  rw [coordinate_rot]
  cases b <;> simp

private def orderOfColors {S : Set (DihedralGroup n)} {t : ℕ}
    (f : Fin (t + 1) ≃ DihedralGroup n) (c : Fin t → DihedralGroup n)
    (hc : ∀ i, Allowed S (c i))
    (hs : ∀ i : Fin t, (f i.castSucc)⁻¹ * f i.succ = c i ∨
      (f i.castSucc)⁻¹ * f i.succ = (c i)⁻¹) :
    HamiltonOrder (mulCayley S) t where
  order := f
  step i := by
    rw [mulCayley_adj]
    have hAllowed : Allowed S ((f i.castSucc)⁻¹ * f i.succ) := by
      rcases hs i with h | h
      · rw [h]; exact hc i
      · rw [h]; exact allowed_inv.mpr (hc i)
    exact ⟨by simpa [inv_mul_eq_one, ne_comm] using hAllowed.1,
      by simpa only [reverse_diff] using hAllowed.2⟩

omit [NeZero n] in
private theorem count_orderOfColors {S : Set (DihedralGroup n)} {t : ℕ}
    (f : Fin (t + 1) ≃ DihedralGroup n) (c : Fin t → DihedralGroup n)
    (hc : ∀ i, Allowed S (c i))
    (hs : ∀ i : Fin t, (f i.castSucc)⁻¹ * f i.succ = c i ∨
      (f i.castSucc)⁻¹ * f i.succ = (c i)⁻¹)
    (g : DihedralGroup n) :
    generatorCount (orderOfColors f c hc hs) g = ∑ i, Weight g (c i) := by
  unfold generatorCount
  apply Finset.sum_congr rfl
  intro i _
  change (if (f i.castSucc)⁻¹ * f i.succ = g then 1 else 0) +
    (if (f i.succ)⁻¹ * f i.castSucc = g then 1 else 0) = Weight g (c i)
  rw [← reverse_diff (f i.castSucc) (f i.succ)]
  change Weight g ((f i.castSucc)⁻¹ * f i.succ) = Weight g (c i)
  rcases hs i with h | h
  · rw [h]
  · rw [h, weight_inv]

private def rowColor (a : ZMod n) (d : (ZMod n)ˣ) (i : Fin (2 * n - 1)) :
    DihedralGroup n :=
  if i.val + 1 = n then sr (-a) else r d

private theorem row_color (hn : 2 ≤ n) (a : ZMod n) (d : (ZMod n)ˣ)
    (i : Fin (2 * n - 1)) :
    (coordinates (rowOrder a d (rowIndex hn i.castSucc)))⁻¹ *
      coordinates (rowOrder a d (rowIndex hn i.succ)) = rowColor a d i ∨
    (coordinates (rowOrder a d (rowIndex hn i.castSucc)))⁻¹ *
      coordinates (rowOrder a d (rowIndex hn i.succ)) = (rowColor a d i)⁻¹ := by
  rcases rowIndex_step hn i with ⟨hi, h₀, h₁⟩ | ⟨hi, x, b, h₀, h₁⟩
  · rw [h₀, h₁, rowColor, if_pos hi, (rowOrder_steps a d).2]
    left
    exact coordinate_ref _ _
  · rw [h₀, h₁, rowColor, if_neg hi, (rowOrder_steps a d).1]
    exact coord_rot_diff _ _ _

private def zigColor (a : ZMod n) (d : (ZMod n)ˣ) (i : Fin (2 * n - 1)) :
    DihedralGroup n :=
  if i.val % 2 = 0 then sr (-a) else r d

private theorem zig_color (hn : 2 ≤ n) (a : ZMod n) (d : (ZMod n)ˣ)
    (i : Fin (2 * n - 1)) :
    (coordinates (zigzagOrder a d (colIndex hn i.castSucc)))⁻¹ *
      coordinates (zigzagOrder a d (colIndex hn i.succ)) = zigColor a d i ∨
    (coordinates (zigzagOrder a d (colIndex hn i.castSucc)))⁻¹ *
      coordinates (zigzagOrder a d (colIndex hn i.succ)) = (zigColor a d i)⁻¹ := by
  let : Fact (1 < n) := ⟨hn⟩
  rcases colIndex_step hn i with ⟨hi, x, h₀, h₁⟩ | ⟨hi, x, hx, h₀, h₁⟩
  · rw [h₀, h₁, zigColor, if_pos hi]
    rcases zigzagOrder_rung a d x with ⟨hb, h⟩ | ⟨hb, h⟩
    · left
      rw [h, ← Prod.eta (zigzagOrder a d (x, false)), hb]
      exact coordinate_ref _ _
    · right
      rw [← reverse_diff, h, ← Prod.eta (zigzagOrder a d (x, true)), hb,
        coordinate_ref]
  · rw [h₀, h₁, zigColor, if_neg (by omega), zigzagOrder_steps a d x hx]
    exact coord_rot_diff _ _ _

private def pairColor (a b : ZMod n) (i : Fin (2 * n - 1)) : DihedralGroup n :=
  if i.val % 2 = 0 then sr (-a) else sr (-b)

private theorem pair_color (hn : 2 ≤ n) (a b : ZMod n) (d : (ZMod n)ˣ)
    (hd : (d : ZMod n) = a - b) (i : Fin (2 * n - 1)) :
    (coordinates (reflectionOrder a d (colIndex hn i.castSucc)))⁻¹ *
      coordinates (reflectionOrder a d (colIndex hn i.succ)) = pairColor a b i ∨
    (coordinates (reflectionOrder a d (colIndex hn i.castSucc)))⁻¹ *
      coordinates (reflectionOrder a d (colIndex hn i.succ)) = (pairColor a b i)⁻¹ := by
  rcases colIndex_step hn i with ⟨hi, x, h₀, h₁⟩ | ⟨hi, x, _, h₀, h₁⟩
  · rw [h₀, h₁, pairColor, if_pos hi]
    left
    simpa [reflectionOrder] using coordinate_ref ((d : ZMod n) * x) a
  · rw [h₀, h₁, pairColor, if_neg (by omega)]
    right
    rw [← reverse_diff]
    have h := (reflectionOrder_steps a b d hd x).2
    change ((coordinates ((reflectionOrder a d (x + 1, false)).1, false))⁻¹ *
      coordinates ((reflectionOrder a d (x, true)).1, true))⁻¹ = (sr (-b))⁻¹
    rw [h, coordinate_ref]

omit [NeZero n] in
private theorem sum_row (hn : 2 ≤ n) (A B : ℕ) :
    (∑ i : Fin (2 * n - 1), if i.val + 1 = n then A else B) =
      A + (2 * n - 2) * B := by
  let j : Fin (2 * n - 1) := ⟨n - 1, by omega⟩
  have h (i : Fin (2 * n - 1)) : i.val + 1 = n ↔ i = j := by
    rw [Fin.ext_iff]
    change i.val + 1 = n ↔ i.val = n - 1
    omega
  simp [h, Finset.sum_ite, Finset.filter_eq', Finset.filter_ne',
    show 2 * n - 1 - 1 = 2 * n - 2 by omega]

private def parityIndex (hn : 2 ≤ n) (b : Fin 2) :
    Fin (n - b.val) ≃ {i : Fin (2 * n - 1) // i.val % 2 = b.val} where
  toFun i := ⟨⟨2 * i.val + b.val, by have := b.isLt; have := i.isLt; omega⟩,
    by change (2 * i.val + b.val) % 2 = b.val; have := b.isLt; omega⟩
  invFun i := ⟨i.val.val / 2, by
    have := i.val.isLt
    have := i.property
    have := b.isLt
    omega⟩
  left_inv i := Fin.ext (by simp only; have := b.isLt; omega)
  right_inv i := Subtype.ext (Fin.ext (by simp only; have := i.property; omega))

omit [NeZero n] in
private theorem sum_parity (hn : 2 ≤ n) (A B : ℕ) :
    (∑ i : Fin (2 * n - 1), if i.val % 2 = 0 then A else B) =
      n * A + (n - 1) * B := by
  have h0 := Fintype.card_congr (parityIndex hn (0 : Fin 2))
  have h1 := Fintype.card_congr (parityIndex hn (1 : Fin 2))
  rw [Fintype.card_fin, Fintype.card_subtype] at h0 h1
  have hnot (i : Fin (2 * n - 1)) : (¬i.val % 2 = 0) ↔ i.val % 2 = 1 := by omega
  simp only [Finset.sum_ite, sum_const, nsmul_eq_mul, hnot]
  have h₀ : n = (univ.filter fun i : Fin (2 * n - 1) => i.val % 2 = 0).card := by
    simpa using h0
  have h₁ : n - 1 = (univ.filter fun i : Fin (2 * n - 1) => i.val % 2 = 1).card := by
    simpa using h1
  rw [← h₀, ← h₁]
  rfl

variable {S : Set (DihedralGroup n)}

private def rowPath (hn : 2 ≤ n) (a : ZMod n) (d : (ZMod n)ˣ)
    (ha : Allowed S (sr (-a))) (hd : Allowed S (r d)) :
    HamiltonOrder (mulCayley S) (2 * n - 1) :=
  orderOfColors (((rowIndex hn).trans (rowOrder a d)).trans coordinates)
    (rowColor a d) (fun i => by unfold rowColor; split <;> assumption) (row_color hn a d)

private def zigPath (hn : 2 ≤ n) (a : ZMod n) (d : (ZMod n)ˣ)
    (ha : Allowed S (sr (-a))) (hd : Allowed S (r d)) :
    HamiltonOrder (mulCayley S) (2 * n - 1) :=
  orderOfColors (((colIndex hn).trans (zigzagOrder a d)).trans coordinates)
    (zigColor a d) (fun i => by unfold zigColor; split <;> assumption) (zig_color hn a d)

private def pairPath (hn : 2 ≤ n) (a b : ZMod n) (d : (ZMod n)ˣ)
    (hd : (d : ZMod n) = a - b) (ha : Allowed S (sr (-a))) (hb : Allowed S (sr (-b))) :
    HamiltonOrder (mulCayley S) (2 * n - 1) :=
  orderOfColors (((colIndex hn).trans (reflectionOrder a d)).trans coordinates)
    (pairColor a b) (fun i => by unfold pairColor; split <;> assumption) (pair_color hn a b d hd)

private theorem count_rowPath (hn : 2 ≤ n) (a : ZMod n) (d : (ZMod n)ˣ)
    (ha : Allowed S (sr (-a))) (hd : Allowed S (r d)) (g : DihedralGroup n) :
    generatorCount (rowPath hn a d ha hd) g = Weight g (sr (-a)) +
      (2 * n - 2) * Weight g (r d) := by
  calc
    _ = ∑ i, Weight g (rowColor a d i) := count_orderOfColors _ _ _ _ _
    _ = _ := by
      simpa only [rowColor, apply_ite] using sum_row hn (Weight g (sr (-a))) (Weight g (r d))

private theorem count_zigPath (hn : 2 ≤ n) (a : ZMod n) (d : (ZMod n)ˣ)
    (ha : Allowed S (sr (-a))) (hd : Allowed S (r d)) (g : DihedralGroup n) :
    generatorCount (zigPath hn a d ha hd) g = n * Weight g (sr (-a)) +
      (n - 1) * Weight g (r d) := by
  calc
    _ = ∑ i, Weight g (zigColor a d i) := count_orderOfColors _ _ _ _ _
    _ = _ := by
      simpa only [zigColor, apply_ite] using sum_parity hn (Weight g (sr (-a))) (Weight g (r d))

private theorem count_pairPath (hn : 2 ≤ n) (a b : ZMod n) (d : (ZMod n)ˣ)
    (hd : (d : ZMod n) = a - b) (ha : Allowed S (sr (-a))) (hb : Allowed S (sr (-b)))
    (g : DihedralGroup n) :
    generatorCount (pairPath hn a b d hd ha hb) g = n * Weight g (sr (-a)) +
      (n - 1) * Weight g (sr (-b)) := by
  calc
    _ = ∑ i, Weight g (pairColor a b i) := count_orderOfColors _ _ _ _ _
    _ = _ := by
      simpa only [pairColor, apply_ite] using sum_parity hn (Weight g (sr (-a))) (Weight g (sr (-b)))

abbrev RotationExponents (S : Set (DihedralGroup n)) :=
  {d : ZMod n // Allowed S (r d)}

abbrev ReflectionExponents (S : Set (DihedralGroup n)) :=
  {a : ZMod n // Allowed S (sr (-a))}

noncomputable instance : Fintype (RotationExponents S) := Fintype.ofFinite _
noncomputable instance : Fintype (ReflectionExponents S) := Fintype.ofFinite _

private theorem exponent_card_lt :
    Fintype.card (RotationExponents S) + Fintype.card (ReflectionExponents S) < 2 * n := by
  classical
  let f : RotationExponents S ⊕ ReflectionExponents S → {g : DihedralGroup n // Allowed S g}
    | .inl d => ⟨r d.val, d.property⟩
    | .inr a => ⟨sr (-a.val), a.property⟩
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp_all [f, Subtype.ext_iff]
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sum] at hcard
  have hlt : Fintype.card {g : DihedralGroup n // Allowed S g} <
      Fintype.card (DihedralGroup n) :=
    Fintype.card_subtype_lt (x := 1) (by simp [Allowed])
  rw [DihedralGroup.card] at hlt
  omega

private theorem sum_rot (d : RotationExponents S) :
    (∑ c : RotationExponents S, Weight (r d.val) (r c.val)) = 2 := by
  classical
  let f (c : RotationExponents S) := r c.val
  let fi (c : RotationExponents S) := (r c.val)⁻¹
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (r.inj h)
  have hfi : Function.Injective fi := fun a b h => hf (inv_injective h)
  have hinv : Allowed S (r (-d.val)) := allowed_inv.mpr d.property
  let e : RotationExponents S := ⟨-d.val, hinv⟩
  have h₁ : ∃ c, f c = r d.val := ⟨d, rfl⟩
  have h₂ : ∃ c, fi c = r d.val := ⟨e, by simp [fi, e]⟩
  unfold Weight
  rw [Finset.sum_add_distrib]
  change (∑ x, if f x = r d.val then 1 else 0) +
    (∑ x, if fi x = r d.val then 1 else 0) = 2
  rw [sum_indicator_injective f hf, sum_indicator_injective fi hfi, if_pos h₁, if_pos h₂]

private theorem sum_ref (a : ReflectionExponents S) :
    (∑ b : ReflectionExponents S, Weight (sr (-a.val)) (sr (-b.val))) = 2 := by
  classical
  let f (b : ReflectionExponents S) := sr (-b.val)
  have hf : Function.Injective f := fun b c h => Subtype.ext (neg_injective (sr.inj h))
  have h : ∃ b, f b = sr (-a.val) := ⟨a, rfl⟩
  have hs := sum_indicator_injective f hf (sr (-a.val))
  rw [if_pos h] at hs
  unfold Weight
  rw [Finset.sum_add_distrib]
  simp only [inv_sr]
  change (∑ x, if f x = sr (-a.val) then 1 else 0) +
    (∑ x, if f x = sr (-a.val) then 1 else 0) = 2
  rw [hs]

private theorem sum_row_zig
    (P : RotationExponents S × ReflectionExponents S →
      HamiltonOrder (mulCayley S) (2 * n - 1))
    (A B : ℕ)
    (hP : ∀ i g, generatorCount (P i) g =
      A * Weight g (sr (-i.2.val)) + B * Weight g (r i.1.val)) :
    (∀ d : RotationExponents S,
      (∑ i, generatorCount (P i) (r d.val)) =
        2 * Fintype.card (ReflectionExponents S) * B) ∧
    (∀ a : ReflectionExponents S,
      (∑ i, generatorCount (P i) (sr (-a.val))) =
        2 * Fintype.card (RotationExponents S) * A) := by
  classical
  constructor
  · intro d
    simp_rw [hP]
    have hzero (a : ReflectionExponents S) : Weight (r d.val) (sr (-a.val)) = 0 := by
      simp [Weight]
    simp_rw [hzero, mul_zero, zero_add, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
    rw [sum_rot d]
    exact (mul_right_comm _ _ _).trans (congrArg (· * B) (mul_comm _ _))
  · intro a
    simp_rw [hP]
    have hzero (d : RotationExponents S) : Weight (sr (-a.val)) (r d.val) = 0 := by
      simp [Weight]
    simp_rw [hzero, mul_zero, add_zero, Fintype.sum_prod_type, ← Finset.mul_sum, sum_ref a]
    simp
    ring

private noncomputable def chosenPair (hn : 2 ≤ n) (σ : Equiv.Perm (ReflectionExponents S))
    (hσ : ∀ a, IsUnit (a.val - (σ a).val)) (a : ReflectionExponents S) :
    HamiltonOrder (mulCayley S) (2 * n - 1) :=
  pairPath hn a.val (σ a).val (hσ a).unit (hσ a).unit_spec a.property (σ a).property

private theorem sum_pair
    (hn : 2 ≤ n) (σ : Equiv.Perm (ReflectionExponents S))
    (hσ : ∀ a, IsUnit (a.val - (σ a).val)) :
    (∀ d : ZMod n, (∑ a, generatorCount (chosenPair hn σ hσ a) (r d)) = 0) ∧
    (∀ b : ReflectionExponents S,
      (∑ a, generatorCount (chosenPair hn σ hσ a) (sr (-b.val))) = 2 * (2 * n - 1)) := by
  classical
  have hp (a : ReflectionExponents S) (g : DihedralGroup n) :
      generatorCount (chosenPair hn σ hσ a) g =
        n * Weight g (sr (-a.val)) + (n - 1) * Weight g (sr (-(σ a).val)) :=
    count_pairPath ..
  constructor
  · intro d
    simp [hp, Weight]
  · intro b
    simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Equiv.sum_comp σ (fun a => Weight (sr (-b.val)) (sr (-a.val))), sum_ref b]
    omega

theorem dihedral_fairTraversal_of_reflection_pairs (hn : 2 ≤ n)
    (hr : IsEmpty (RotationExponents S)) (hf : Nonempty (ReflectionExponents S))
    (σ : Equiv.Perm (ReflectionExponents S)) (hσ : ∀ a, IsUnit (a.val - (σ a).val)) :
    FairTraversal (mulCayley S) := by
  apply fair_cayley_of_orders (chosenPair hn σ hσ) (2 * (2 * n - 1)) (by omega)
  intro g hg h
  cases g with
  | r d => exact (hr.false ⟨d, hg, h⟩).elim
  | sr a =>
    let b : ReflectionExponents S := ⟨-a, by simpa using (show Allowed S (sr a) from ⟨hg, h⟩)⟩
    simpa [b] using (sum_pair hn σ hσ).2 b

private theorem fair_of_high_profile (hn : 2 ≤ n)
    (hr : Nonempty (RotationExponents S)) (hf : Nonempty (ReflectionExponents S))
    (unitRot : ∀ d : RotationExponents S, IsUnit d.val)
    (h : ℕ) (hh : 1 < h) (hht : h ≤ 2 * n - 1)
    (hhi : (2 * n - 1) * Fintype.card (ReflectionExponents S) ≤
      (Fintype.card (RotationExponents S) + Fintype.card (ReflectionExponents S)) * h)
    (Q : RotationExponents S × ReflectionExponents S →
      HamiltonOrder (mulCayley S) (2 * n - 1))
    (hQrot : ∀ d : RotationExponents S,
      (∑ i, generatorCount (Q i) (r d.val)) =
        2 * Fintype.card (ReflectionExponents S) * (2 * n - 1 - h))
    (hQref : ∀ a : ReflectionExponents S,
      (∑ i, generatorCount (Q i) (sr (-a.val))) =
        2 * Fintype.card (RotationExponents S) * h) :
    FairTraversal (mulCayley S) := by
  classical
  let t := 2 * n - 1
  let m := Fintype.card (RotationExponents S)
  let l := Fintype.card (ReflectionExponents S)
  have hm : 0 < m := Fintype.card_pos
  have hl : 0 < l := Fintype.card_pos
  have hdeg : m + l ≤ t := by have := exponent_card_lt (S := S); omega
  have hlo : 2 * m + 2 * l ≤ t * (2 * l) := by
    have le : m + l ≤ t * l := hdeg.trans (Nat.le_mul_of_pos_right _ hl)
    simpa only [Nat.mul_add, Nat.mul_left_comm 2 t l] using Nat.mul_le_mul_left 2 le
  have hhi' : t * (2 * l) ≤ (2 * m + 2 * l) * h := by
    calc
      t * (2 * l) = 2 * (t * l) := by ring
      _ ≤ 2 * ((m + l) * h) := Nat.mul_le_mul_left 2 hhi
      _ = (2 * m + 2 * l) * h := by ring
  obtain ⟨u, v, huv, href, hrot⟩ := mixed_profile t h m (2 * l) (by omega) hh hht hlo hhi'
  let P (i : RotationExponents S × ReflectionExponents S) :=
    rowPath hn i.2.val (unitRot i.1).unit i.2.property
      (by rw [(unitRot i.1).unit_spec]; exact i.1.property)
  have hP := sum_row_zig P 1 (2 * n - 2) (fun i g => by
    simp only [P, one_mul, count_rowPath, (unitRot i.1).unit_spec])
  have ht : 0 < t := by omega
  have hhp : 0 < h - 1 := by omega
  let k := 4 * (h - 1) * t * m * l
  apply fair_cayley_mix P Q u v k huv (by dsimp [k]; positivity)
  intro g hg hmem
  cases g with
  | r d =>
    let a : RotationExponents S := ⟨d, hg, hmem⟩
    change u * (∑ i, generatorCount (P i) (r a.val)) +
      v * (∑ i, generatorCount (Q i) (r a.val)) = k
    rw [hP.1 a, hQrot a, show 2 * n - 2 = t - 1 by omega]
    calc
      _ = (2 * l) * (u * (t - 1) + v * (t - h)) := by ring
      _ = k := by rw [hrot]; dsimp [k]; ring
  | sr a =>
    let b : ReflectionExponents S := ⟨-a, by simpa using (show Allowed S (sr a) from ⟨hg, hmem⟩)⟩
    have hb : sr a = sr (-b.val) := by simp [b]
    rw [hb, hP.2 b, hQref b]
    calc
      _ = (2 * m) * (u * 1 + v * h) := by ring
      _ = k := by rw [href]; dsimp [k]; ring

/-- As in G4, the zigzag profile suffices when the target reflection count is at most `n`. -/
theorem dihedral_fairTraversal_of_unit_rotations (hn : 2 ≤ n)
    (hr : Nonempty (RotationExponents S)) (hf : Nonempty (ReflectionExponents S))
    (unitRot : ∀ d : RotationExponents S, IsUnit d.val)
    (hbound : (n - 1) * Fintype.card (ReflectionExponents S) ≤
      n * Fintype.card (RotationExponents S)) :
    FairTraversal (mulCayley S) := by
  let Q (i : RotationExponents S × ReflectionExponents S) :=
    zigPath hn i.2.val (unitRot i.1).unit i.2.property
      (by rw [(unitRot i.1).unit_spec]; exact i.1.property)
  have hQ := sum_row_zig Q n (n - 1) (fun i g => by
    simp only [Q, count_zigPath, (unitRot i.1).unit_spec])
  refine fair_of_high_profile hn hr hf unitRot n (by omega) (by omega) ?_ Q ?_ ?_
  · have hn' : 2 * n - 1 = n + (n - 1) := by omega
    let l := Fintype.card (ReflectionExponents S)
    let m := Fintype.card (RotationExponents S)
    calc
      (2 * n - 1) * l = n * l + (n - 1) * l := by rw [hn', Nat.add_mul]
      _ ≤ n * l + n * m := Nat.add_le_add_left hbound _
      _ = (m + l) * n := by ring
  · simpa only [show 2 * n - 1 - n = n - 1 by omega] using hQ.1
  · exact hQ.2

theorem dihedral_fairTraversal_of_unit_rotations_and_pairs (hn : 2 ≤ n)
    (hr : Nonempty (RotationExponents S)) (hf : Nonempty (ReflectionExponents S))
    (unitRot : ∀ d : RotationExponents S, IsUnit d.val)
    (σ : Equiv.Perm (ReflectionExponents S)) (hσ : ∀ a, IsUnit (a.val - (σ a).val)) :
    FairTraversal (mulCayley S) := by
  let Q (i : RotationExponents S × ReflectionExponents S) := chosenPair hn σ hσ i.2
  refine fair_of_high_profile hn hr hf unitRot (2 * n - 1) (by omega) le_rfl ?_ Q ?_ ?_
  · rw [Nat.mul_comm (2 * n - 1)]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · intro d
    simp [Q, Fintype.sum_prod_type, (sum_pair hn σ hσ).1]
  · intro a
    simp [Q, Fintype.sum_prod_type, (sum_pair hn σ hσ).2]
    ring

omit [NeZero n] in
private theorem walk_preserves {G : SimpleGraph (DihedralGroup n)}
    (P : DihedralGroup n → Prop) (step : ∀ {x y}, G.Adj x y → P x → P y)
    {x y} (w : G.Walk x y) : P x → P y := by
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun hx => ih (step h hx)

omit [NeZero n] in
private theorem allowed_of_adj {x y : DihedralGroup n} (h : (mulCayley S).Adj x y) :
    Allowed S (x⁻¹ * y) := by
  rw [mulCayley_adj] at h
  exact ⟨by simpa [inv_mul_eq_one, ne_comm] using h.1,
    by simpa only [reverse_diff] using h.2⟩

omit [NeZero n] in
private theorem reflection_nonempty (hc : (mulCayley S).Connected) :
    Nonempty (ReflectionExponents S) := by
  by_contra hf
  let P : DihedralGroup n → Prop
    | r _ => True
    | sr _ => False
  have hstep : ∀ {x y}, (mulCayley S).Adj x y → P x → P y := by
    rintro (x | x) (y | y) h hx
    · trivial
    · exact hf ⟨⟨-(y + x), by simpa using allowed_of_adj h⟩⟩
    · exact hx.elim
    · exact hx
  obtain ⟨w⟩ := hc (r 0) (sr 0)
  exact walk_preserves P hstep w trivial

private theorem reflection_card_of_no_rotations (hn : 2 ≤ n) (hc : (mulCayley S).Connected)
    (hr : IsEmpty (RotationExponents S)) : 2 ≤ Fintype.card (ReflectionExponents S) := by
  by_contra! hcard
  have : Subsingleton (ReflectionExponents S) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨a⟩ := reflection_nonempty hc
  let z := sr (-a.val)
  let P (x : DihedralGroup n) := x = 1 ∨ x = z
  have hstep : ∀ {x y}, (mulCayley S).Adj x y → P x → P y := by
    intro x y h hx
    have hallowed := allowed_of_adj h
    have hz : x⁻¹ * y = z := by
      cases hd : x⁻¹ * y with
      | r d => exact (hr.false ⟨d, hd ▸ hallowed⟩).elim
      | sr d =>
        let b : ReflectionExponents S := ⟨-d, by simpa using (hd ▸ hallowed : Allowed S (sr d))⟩
        have he : b = a := Subsingleton.elim _ _
        simp [z, ← he, b]
    have hy : y = x * z := by rw [← hz]; simp
    rcases hx with hx | hx <;> simp [P, hy, hx, z]
  obtain ⟨w⟩ := hc 1 (r 1)
  rcases walk_preserves P hstep w (Or.inl rfl) with h | h
  · let : Fact (1 < n) := ⟨hn⟩
    exact one_ne_zero (r.inj (h.trans (r_zero.symm)))
  · change r 1 = sr (-a.val) at h
    cases h

private theorem exists_reflection_derangement {X : Type*} [Fintype X]
    (h : 2 ≤ Fintype.card X) : ∃ σ : Equiv.Perm X, ∀ a, σ a ≠ a := by
  let e := Fintype.equivFin X
  let : NeZero (Fintype.card X) := ⟨by omega⟩
  refine ⟨(e.trans (finRotate _)).trans e.symm, fun a ha => ?_⟩
  have he := congrArg e ha
  have hc : finRotate _ (e a) = e a := by simpa [Equiv.trans_apply] using he
  rw [finRotate_apply] at hc
  have hzero : (1 : Fin (Fintype.card X)) = 0 := add_left_cancel (hc.trans (add_zero _).symm)
  have hval := congrArg Fin.val hzero
  simp [Nat.mod_eq_of_lt (show 1 < Fintype.card X by omega)] at hval

/-- Every connected undirected Cayley graph of prime rotation order has a fair traversal. -/
theorem dihedral_fairTraversal_prime {p : ℕ} (hp : p.Prime)
    (S : Set (DihedralGroup p)) (hc : (mulCayley S).Connected) :
    FairTraversal (mulCayley S) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hf := reflection_nonempty hc
  have hrot (d : RotationExponents S) : IsUnit d.val := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact d.property.1 (by simp [hz])
  by_cases hr : Nonempty (RotationExponents S)
  · by_cases hcard : 2 ≤ Fintype.card (ReflectionExponents S)
    · obtain ⟨σ, hσ⟩ := exists_reflection_derangement hcard
      apply dihedral_fairTraversal_of_unit_rotations_and_pairs hp.two_le hr hf hrot σ
      intro a
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hσ a (Subtype.ext h.symm)))
    · have hm : 0 < Fintype.card (RotationExponents S) := Fintype.card_pos
      apply dihedral_fairTraversal_of_unit_rotations hp.two_le hr hf hrot
      have h₁ : Fintype.card (ReflectionExponents S) ≤ 1 := by omega
      exact (Nat.mul_le_mul_left _ h₁).trans (by
        rw [Nat.mul_one]; exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ hm))
  · have he : IsEmpty (RotationExponents S) := not_nonempty_iff.mp hr
    obtain ⟨σ, hσ⟩ := exists_reflection_derangement
      (reflection_card_of_no_rotations hp.two_le hc he)
    apply dihedral_fairTraversal_of_reflection_pairs hp.two_le he hf σ
    intro a
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hσ a (Subtype.ext h.symm)))

#print axioms dihedral_fairTraversal_prime

end Dihedral

end Gillibert
