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

**Checked data.** [Exact values of \(h(N)\)](min-degree.md) through
45 give \(\max_{5\le N\le45}(\sqrt N-h(N))=1\).
The saved order-27 witness has minimum degree 5; no polarity
parent of order at most 16 attains it. The specific witness also
fails to [embed](polarity-parents.md#the-saved-order-27-witness-in-larger-geometries)
at order 17, in classical order 19, or in the collinearity graph
of \(GQ(2,4)\). Neither the [edge-repair search](gap-search.md) nor the
[Sidon sum search](sidon-sum.md) improved the recorded deletion
minimum degrees at the six larger test orders. Those six comparisons
are heuristic, not upper bounds.

**Remaining questions.** Can a non-deletion construction keep minimum
degree at least \(\sqrt N-O(1)\) in arbitrarily wide
prime-power gaps? Can sufficiently many edges be added back after
deletion without creating a \(C_4\)? Does the order-27 witness admit
a larger polarity embedding or a useful finite-geometric description?
The small-order data and the obstructions above settle none of these.
