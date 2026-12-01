module

public import FairTraversal.Defs
public import FairTraversal.Paths
public import FairTraversal.Cayley
public import FairTraversal.Averaging
public import FairTraversal.RatWeights
public import FairTraversal.ProfileConvexHull
public import FairTraversal.Prefix
public import FairTraversal.BlockLift
public import FairTraversal.Transport
public import FairTraversal.ClassTwo.Commutator
public import FairTraversal.ClassTwo.Sweep
public import FairTraversal.ClassTwo.Transversal
public import FairTraversal.ClassTwo.Functional
public import FairTraversal.ClassTwo.CyclicDefect
public import FairTraversal.ClassTwo.Enlarge
public import FairTraversal.ClassTwo.Main
public import FairTraversal.SmallOrder
public import FairTraversal.Deletion
public import FairTraversal.PGroup.CosetCycle
public import FairTraversal.PGroup.OrderP
public import FairTraversal.PrimeFourth.Main

/-!
# Fair traversals for Cayley graphs of odd `p`-groups of class at most two and of order `p ^ 4`

Root of the proof development used by `Solution.lean`. In the module docstrings, "the paper" is
the draft `programs/gillibert/paper/pgroups.pdf` of the public repository `lnv-louis/math`
(Theorem 3.1, cyclic case, Corollary 3.2, and the order-`p ^ 4` results of Sections 2 and 4). The Lean proof follows the paper's recursion along
prefix subgroups, but proves the cyclic-defect lift (Lemma 3.3) without the paper's quotient group
and coordinates: see `FairTraversal/ClassTwo/Transversal.lean` and `FairTraversal/ClassTwo/Sweep.lean`.
The order-`p ^ 4` theorem (`FairTraversal/PrimeFourth/Main.lean`) combines deletion mixing
(`FairTraversal/Deletion.lean`), coset cycles in `p`-groups (`FairTraversal/PGroup/`) and sweep
lifts for groups of order `p ^ 4` that are not of class two (`FairTraversal/PrimeFourth/`).
-/
