import Std.Tactic.BVDecide

namespace Frankl.ThreeTriples

-- Bit r indicates that the row with point-mask r belongs to the family.
abbrev Family := BitVec 16

def absorbs (K : Family) (r : Nat) : Bool :=
  (List.range 16).all fun s => !K.getLsbD s || K.getLsbD (r ||| s)

def closed (K : Family) : Bool :=
  (List.range 16).all (fun r => !K.getLsbD r || absorbs K r) &&
    absorbs K 7 && absorbs K 11 && absorbs K 13

def sumWeights (K : Family) (weights : List (BitVec 8)) : BitVec 8 :=
  ((List.range 16).zip weights).foldl
    (fun total (r, w) => total + (if K.getLsbD r then w else 0)) 0

-- Positive and negative parts of the row scores for point weights (3, 2, 2, 2).
-- Each whole list sums to 30, so neither 8-bit sum wraps.
def positive (K : Family) : BitVec 8 :=
  sumWeights K [0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0, 5, 0, 5, 3, 9]

def negative (K : Family) : BitVec 8 :=
  sumWeights K [9, 3, 5, 0, 5, 0, 1, 0, 5, 0, 1, 0, 1, 0, 0, 0]

/-- The only nonempty tight masks are the full cube and the 12-row exception. -/
theorem certificate (K : Family) (h : closed K = true) :
    negative K ≤ positive K ∧
      (negative K = positive K → K = 0 ∨ K = 64981 ∨ K = 65535) := by
  simp [closed, absorbs, positive, negative, sumWeights, List.range, List.range.loop,
    List.all, List.zip, List.zipWith, List.foldl] at h ⊢
  bv_decide

theorem exception_counts :
    let K : Family := 64981
    ((List.range 16).filter K.getLsbD).length = 12 ∧
      (List.range 4).map (fun i =>
        ((List.range 16).filter (fun r => K.getLsbD r && r.testBit i)).length) = [4, 7, 7, 7] := by
  decide

end Frankl.ThreeTriples
