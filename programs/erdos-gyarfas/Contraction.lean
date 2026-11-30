import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace ErdosGyarfas

open SimpleGraph

private def shifts : Array Int :=
  #[-29, -19, -13, 13, 21, -27, 27, 33, -13, 13, 19, -21, -33, 29]

private def quotientVertex (v : Nat) : Fin 69 := Fin.ofNat 69 v

private def chord (v : Nat) : Fin 69 :=
  quotientVertex (((v : Int) + shifts[v % 14]!) % 70).toNat

private def neighbors (u : Fin 69) : List (Fin 69) :=
  if u = 0 then [1, 68, chord 0, chord 69]
  else [u - 1, u + 1, chord u.val]

/-- The Harries graph with its Hamiltonian edge from 69 to 0 contracted. -/
def contractedHarries : SimpleGraph (Fin 69) where
  Adj u v := v ∈ neighbors u ∧ u ∈ neighbors v ∧ u ≠ v
  symm.symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

instance : DecidableRel contractedHarries.Adj := fun u v => by
  change Decidable (v ∈ neighbors u ∧ u ∈ neighbors v ∧ u ≠ v)
  infer_instance

private def closes (root prev u : Fin 69) : Nat → Bool
  | 0 => u == root
  | k + 1 => (neighbors u).any (fun v => v != prev && closes root u v k)

private theorem closes_of_trail {root prev u : Fin 69}
    (p : contractedHarries.Walk u root) (hp : p.IsTrail)
    (hprev : s(prev, u) ∉ p.edges) :
    closes root prev u p.length = true := by
  induction p generalizing prev with
  | nil => simp [closes]
  | @cons u v w hadj p ih =>
    rw [Walk.length_cons, closes, List.any_eq_true]
    have hne : v ≠ prev := by
      intro heq
      subst v
      apply hprev
      rw [Walk.edges_cons, Sym2.eq_swap]
      exact List.mem_cons_self
    obtain ⟨ht, he⟩ := (Walk.isTrail_cons hadj p).mp hp
    exact ⟨v, hadj.1, by simpa [hne] using ih ht he⟩

private def hasNonbacktrackingClosure (length : Nat) : Bool :=
  (List.finRange 69).any fun u =>
    (neighbors u).any fun v => closes u u v (length - 1)

private theorem closure_of_cycle {u : Fin 69}
    (p : contractedHarries.Walk u u) (hp : p.IsCycle) :
    hasNonbacktrackingClosure p.length = true := by
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | @cons u v _ hadj p =>
    rw [hasNonbacktrackingClosure, List.any_eq_true]
    refine ⟨u, List.mem_finRange u, ?_⟩
    rw [List.any_eq_true]
    obtain ⟨ht, he⟩ := (Walk.isTrail_cons hadj p).mp hp.isTrail
    refine ⟨v, hadj.1, ?_⟩
    simpa only [Walk.length_cons, Nat.add_sub_cancel] using closes_of_trail p ht he

theorem contractedHarries_degree (v : Fin 69) :
    contractedHarries.degree v = if v = 0 then 4 else 3 := by
  revert v
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem contractedHarries_no_short_cycle {v : Fin 69}
    (p : contractedHarries.Walk v v) (hp : p.IsCycle) :
    p.length ≠ 3 ∧ p.length ≠ 4 ∧ p.length ≠ 5 ∧ p.length ≠ 6 ∧ p.length ≠ 8 := by
  have h := closure_of_cycle p hp
  have excluded (k : Nat) (hk : hasNonbacktrackingClosure k = false) :
      p.length ≠ k := by
    intro e
    rw [e, hk] at h
    cases h
  exact ⟨excluded 3 (by decide), excluded 4 (by decide), excluded 5 (by decide),
    excluded 6 (by decide), excluded 8 (by decide)⟩

private def cycle16 : contractedHarries.Walk 0 0 :=
  Walk.cons (v := 1) (by decide) <| Walk.cons (v := 2) (by decide) <|
  Walk.cons (v := 3) (by decide) <| Walk.cons (v := 4) (by decide) <|
  Walk.cons (v := 5) (by decide) <| Walk.cons (v := 6) (by decide) <|
  Walk.cons (v := 7) (by decide) <| Walk.cons (v := 8) (by decide) <|
  Walk.cons (v := 9) (by decide) <| Walk.cons (v := 10) (by decide) <|
  Walk.cons (v := 11) (by decide) <| Walk.cons (v := 12) (by decide) <|
  Walk.cons (v := 13) (by decide) <| Walk.cons (v := 42) (by decide) <|
  Walk.cons (v := 41) (by decide) <| Walk.cons (by decide) Walk.nil

theorem contractedHarries_has_cycle16 :
    ∃ p : contractedHarries.Walk 0 0, p.IsCycle ∧ p.length = 16 := by
  refine ⟨cycle16, ?_, rfl⟩
  rw [Walk.isCycle_def]
  refine ⟨⟨by decide⟩, ?_, by decide⟩
  intro h
  have he := congrArg Walk.length h
  change 16 = 0 at he
  omega

#print axioms contractedHarries_degree
#print axioms contractedHarries_no_short_cycle
#print axioms contractedHarries_has_cycle16

end ErdosGyarfas
