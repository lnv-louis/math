import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic

namespace Erdos552

open SimpleGraph

def LeafStar (n : ℕ) : SimpleGraph (Unit ⊕ Fin n) :=
  completeBipartiteGraph Unit (Fin n)

/-- The predicate $R(C_4,K_{1,n})\le N$, in its finite Ramsey form. -/
def RamseyBound (n N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), ¬ (cycleGraph 4).IsContained G →
    (LeafStar n).IsContained Gᶜ

theorem star_contained_iff_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (n : ℕ) :
    (LeafStar n).IsContained G ↔ ∃ v, n ≤ G.degree v := by
  rw [isContained_iff_exists_le_comap]
  constructor
  · rintro ⟨f, hf⟩
    let v := f (Sum.inl ())
    let e : Fin n ↪ G.neighborSet v :=
      ⟨fun i => ⟨f (Sum.inr i), hf (show (LeafStar n).Adj (Sum.inl ()) (Sum.inr i) from
        by simp [LeafStar, completeBipartiteGraph])⟩,
        fun i j h => Sum.inr.inj (f.injective (congrArg Subtype.val h))⟩
    refine ⟨v, ?_⟩
    rw [← G.card_neighborSet_eq_degree v]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e
  · rintro ⟨v, hv⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin n) (β := G.neighborSet v) (by
        rw [Fintype.card_fin, G.card_neighborSet_eq_degree]
        exact hv)
    let f : Unit ⊕ Fin n → V := Sum.elim (fun _ => v) (fun i => (e i).val)
    have hn (i : Fin n) : G.Adj v (e i).val := (e i).property
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => simp
        | inr j => exact False.elim ((hn j).ne hab)
      | inr i =>
        cases b with
        | inl b => exact False.elim ((hn i).ne hab.symm)
        | inr j => exact congrArg Sum.inr (e.injective (Subtype.ext hab))
    · intro a b hab
      change G.Adj (f a) (f b)
      cases a <;> cases b <;> simp_all [LeafStar, completeBipartiteGraph, f, Adj.symm]

/-- Complement-star reduction R2.H1, using the strict threshold $N-n$. -/
theorem complement_star_iff_degree_lt {n N : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    (LeafStar n).IsContained Gᶜ ↔ ∃ v, G.degree v < N - n := by
  rw [star_contained_iff_degree]
  simp only [degree_compl, Fintype.card_fin]
  apply exists_congr
  intro v
  omega

/-- At this order every four-cycle-free graph has minimum degree at most
$\lfloor\sqrt{N}\rfloor-2$; this is the bound on the maximum $\mu(N)$. -/
def DeficitTwo (N : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
    ¬ (cycleGraph 4).IsContained G → ∃ v, G.degree v ≤ N.sqrt - 2

private theorem bound_iff {n N : ℕ} (hn : 0 < n) :
    RamseyBound n N ↔
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        ¬ (cycleGraph 4).IsContained G → ∃ v, G.degree v < N - n := by
  classical
  constructor
  · intro h G _ hG
    exact (complement_star_iff_degree_lt hn G).mp (h G hG)
  · intro h G hG
    exact (complement_star_iff_degree_lt hn G).mpr (h G hG)

private theorem order_gt_leaves {n N : ℕ} (hn : 0 < n) (h : RamseyBound n N) : n < N := by
  have hfree : ¬ (cycleGraph 4).IsContained (⊥ : SimpleGraph (Fin N)) := by
    rw [isContained_iff_exists_le_comap]
    rintro ⟨f, hf⟩
    exact hf (show (cycleGraph 4).Adj 0 1 by decide)
  obtain ⟨v, hv⟩ := (bound_iff hn).mp h ⊥ hfree
  omega

private theorem deficit_to_bound {N : ℕ} (hN : 4 ≤ N) (h : DeficitTwo N) :
    let n := N + 1 - N.sqrt
    0 < n ∧ RamseyBound n N ∧ (N : ℝ) ≤ n + Real.sqrt n - 1/2 := by
  let d := N.sqrt
  let n := N + 1 - d
  change 0 < n ∧ RamseyBound n N ∧ (N : ℝ) ≤ n + Real.sqrt n - 1/2
  have hd : 2 ≤ d := Nat.le_sqrt.mpr hN
  have hdN : d ≤ N := Nat.sqrt_le_self N
  have hdsq : d*d ≤ N := Nat.sqrt_le N
  have heq : n + d = N + 1 := by dsimp [n]; omega
  have hn : 0 < n := by omega
  refine ⟨hn, (bound_iff hn).mpr ?_, ?_⟩
  · intro G _ hG
    obtain ⟨v, hv⟩ := h G hG
    exact ⟨v, by change G.degree v ≤ d-2 at hv; omega⟩
  · have heqR : (n : ℝ) + d = (N : ℝ) + 1 := by exact_mod_cast heq
    have hdsqR : (d : ℝ)*(d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdsq
    have h₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hs : (d : ℝ)-1/2 < Real.sqrt n := (Real.lt_sqrt (by linarith)).mpr (by nlinarith)
    linarith

private theorem bound_to_deficit {n N : ℕ} (hn : 0 < n) (h : RamseyBound n N)
    (hR : (N : ℝ) ≤ n + Real.sqrt n - 1/2) : DeficitTwo N := by
  have hN := order_gt_leaves hn h
  let k := N-n
  have hk : n+k = N := by dsimp [k]; omega
  have hkR : (n : ℝ) + (k : ℝ) = (N : ℝ) := by exact_mod_cast hk
  have hs : (k : ℝ)+1/2 ≤ Real.sqrt n := by linarith
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  have hlt : (k : ℝ)^2 + (k : ℝ) < n := by
    nlinarith [sq_nonneg (Real.sqrt n - ((k : ℝ)+1/2)),
      mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ Real.sqrt n + ((k : ℝ)+1/2) by positivity)]
  have hltN : k^2+k < n := by exact_mod_cast hlt
  have hksq : (k+1)^2 ≤ N := by
    rw [show (k+1)^2 = k^2 + k + k + 1 by ring]
    omega
  have hd := Nat.le_sqrt'.mpr hksq
  intro G _ hG
  obtain ⟨v, hv⟩ := (bound_iff hn).mp h G hG
  exact ⟨v, by change G.degree v < k at hv; omega⟩

/-- Infinitely many deficit-two orders are equivalent to the half-unit saving
in Erdős #552(ii). The Ramsey bound is written as the existence of an integer
witness order not exceeding the real upper bound. -/
theorem infinitely_many_deficit_two_iff_half_saving :
    {N : ℕ | DeficitTwo N}.Infinite ↔
      {n : ℕ | 0 < n ∧ ∃ N : ℕ, RamseyBound n N ∧
        (N : ℝ) ≤ n + Real.sqrt n - 1/2}.Infinite := by
  rw [Set.infinite_iff_exists_gt, Set.infinite_iff_exists_gt]
  constructor
  · intro h B
    obtain ⟨N, hN, hlarge⟩ := h ((B+2)*(B+2))
    have hd : B+2 ≤ N.sqrt := Nat.le_sqrt.mpr hlarge.le
    have hdsq := Nat.sqrt_le N
    have hnB : B < N+1-N.sqrt := by
      have htwo : 2 * N.sqrt ≤ N.sqrt * N.sqrt :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨hn, hRam, hR⟩ := deficit_to_bound (by nlinarith) hN
    exact ⟨N+1-N.sqrt, ⟨hn, N, hRam, hR⟩, hnB⟩
  · intro h B
    obtain ⟨n, ⟨hn, N, hRam, hR⟩, hnB⟩ := h B
    exact ⟨N, bound_to_deficit hn hRam hR, lt_trans hnB (order_gt_leaves hn hRam)⟩

end Erdos552
