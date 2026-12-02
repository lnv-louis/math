# Erdős 552(ii): construction results and limits

**Status: open.** With \(h(N)\) the largest minimum degree of a
\(C_4\)-free graph on \(N\) vertices, the [negation of 552(ii)](extremal-barrier.md)
is equivalent to \(h(N)\ge\sqrt N-D\) at every sufficiently large
order for some fixed \(D\). This would imply the still stronger-than-known
all-order lower bound \(\operatorname{ex}(N,C_4)\ge \tfrac12N^{3/2}-O(N)\).
An edge lower bound alone does not give the required minimum degree
at the same order.

**Algebraic constructions.** [Structured deletions](algebraic-deletions.md)
from polarity, Bose–Chowla, Spence–Ruzsa and Hughes–Cilleruelo
parents together give \(\delta>\sqrt N-5\) throughout
\([q^2-3q+2,q^2+q+1]\) for each prime power \(q\ge3\). The spectral
and moment bounds cover arbitrary induced deletions from the
listed families with \(q\le N/16\): a bounded deficit then forces
\(q=\sqrt N+O(1)\). CRT prime-power gaps rule out that route at
infinitely many orders. [Edge edits](edge-modification.md) with
no net edge gain retain the polarity spectral ceiling, and
[gluing](non-deletion.md) around an intact polarity core of
order \(\omega(\sqrt N)\) cannot maintain a bounded deficit.
These statements leave larger parents and net-gaining edits open.
Over a field of even order \(q\), [square-grid deletions](square-structure.md#a-separate-algebraic-construction-in-a-near-square-band)
give \(\delta\ge q-2t\) on \((q-t)^2\) vertices. In particular
the deficit is at most one at \((2^e-1)^2\), including infinitely
many non-prime-power square roots, but always next to a field order.

**Checked data.** [Exact values of \(h(N)\)](min-degree.md) through
45 give \(\max_{5\le N\le45}(\sqrt N-h(N))=1\); the
[intervals through 143](min-degree-extended.csv) certify deficit below two.
The saved order-27 witness has minimum degree 5; no polarity
parent of order at most 16 attains it. The specific witness also
fails to [embed](polarity-parents.md#the-saved-order-27-witness-in-larger-geometries)
at order 17, in classical order 19, or in the collinearity graph
of \(GQ(2,4)\). Neither the [edge-repair search](gap-search.md) nor the
[Sidon sum search](sidon-sum.md) improved the recorded deletion
minimum degrees at the six larger test orders. Those six comparisons
are heuristic, not upper bounds. At order 196 a subsequent
square-grid deletion improved the sampled degree from 11 to 12.

**Square orders and lifts.** [Even-square rigidity](square-orders.md)
forces \(m\)-regularity if \(\delta\ge m\) on \(m^2\) vertices
with \(m\) even. At 36 there are [two verified degree-six graphs](square-structure.md),
one a \(C_3\) lift allowing double matching joins and an internal
triangle. Their leaves are not clique unions, so the missing
order-six plane does not prevent \(h(36)=6\). The
[complete-base lift augmented by full internal matchings](square-voltage.md),
in contrast, does force a plane. The checked bounds are
\(9\le h(100)\le10\) and \(11\le h(144)\le12\). At 100,
[orbit restrictions](square-symmetry.md) force any order-25
group action to be free, but budget-limited orbit SAT has not
decided the degree-ten question.

**Remaining questions.** Can a non-deletion construction keep minimum
degree at least \(\sqrt N-O(1)\) in arbitrarily wide
prime-power gaps? Can sufficiently many edges be added back after
deletion without creating a \(C_4\)? Does the order-27 witness admit
a larger polarity embedding or a useful finite-geometric description?
Can the order-36 lift mechanism reach the same deficit at larger
squares? The small-order data and the obstructions above settle
none of these.
