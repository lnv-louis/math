# Deletion bounds for near-square algebraic parents

Let \(A\) be a symmetric parent adjacency matrix, retaining loops
and counting each loop once in the row sum \(d\). Suppose distinct
vertices have at most one common neighbor (with loops counted).
If the pairs without a common neighbor are exactly the distinct
pairs within parts of \(r\) partitions, with no pair in two
partitions, write \(B_i\) for the \(0/1\) matrix of belonging to
the same part in partition \(i\), including the diagonal. Then
\[
A^2=(d+r-1)I+J-\sum_i B_i.
\]
Each \(B_i\) is positive semidefinite, so \(A\) has norm at most
\(\lambda=\sqrt{d+r-1}\) on \(1^\perp\). For a retained set \(U\)
of size \(N\) in a parent of size \(v\), put \(z=A1_U\). The moments
for the integer-degree method are
\[
\sum_x z_x=dN,\qquad
\sum_x z_x^2=(d+r-1)N+N^2-\sum_i\sum_{C\text{ in partition }i}|U\cap C|^2.
\]
Splitting \(1_U\) into its constant and orthogonal components gives
\[
\delta(G[U])\le\frac{dN}{v}+\lambda(1-N/v)-\frac{L_U}{N},
\]
where \(G\) has its loops removed and \(L_U\) counts the loops on
\(U\). Further edge deletions cannot improve the bound.

| Looped parent | \(v\) | \(d\) | Partition parts (cosets in sum graphs) |
|---|---:|---:|---|
| Projective-plane polarity, including Singer sums | \(q^2+q+1\) | \(q+1\) | none |
| Planar-function sums | \(q^2\) | \(q\) | cosets of the forbidden subgroup of size \(q\) |
| Bose–Chowla sums | \(q^2-1\) | \(q\) | cosets of \(\mathbb F_q^\times\) |
| Füredi vector graph, \(t=1\) | \(q^2-1\) | \(q\) | nonzero vectors of a fixed projective direction |
| Spence–Ruzsa sums | \(q(q-1)\) | \(q-1\) | cosets of the two coordinate subgroups |
| Hughes–Cilleruelo sums | \((q-1)^2\) | \(q-2\) | cosets of the two coordinate subgroups and the diagonal |

For a Sidon sum graph the zero-codegree pairs are precisely those
whose difference is nonidentity and missing from the ordered
differences of the marks. See [Eberhard–Manners](https://doi.org/10.37236/11191)
for the constructions. The holes follow directly:

- For planar functions, \((x,f(x))\) has first-coordinate difference
  zero only for equal marks, and planarity fills all other differences.
- For Bose, use \(\theta+a\) in \(\mathbb F_{q^2}^\times\), with
  \(a\in\mathbb F_q\) and \(\theta\notin\mathbb F_q\). A ratio of
  distinct marks cannot belong to \(\mathbb F_q^\times\);
  the \(q(q-1)\) distinct ratios fill the complement.
- For Spence–Ruzsa, use \((x,x)\) in
  \(\mathbb F_q^\times\times(\mathbb F_q,+)\). A distinct pair has
  nonidentity ratio and nonzero additive difference, and
  \((q-1)(q-2)\) distinct differences fill the complement.
  This group is cyclic for prime \(q\); the construction also
  works for prime powers in a noncyclic group.
- For Hughes–Cilleruelo, use \((x,1-x)\) with \(x\ne0,1\).
  Neither ratio of a distinct pair is \(1\), and the ratios cannot
  coincide since \(x/y=(1-x)/(1-y)\) forces \(x=y\).
  The complement of the three subgroups has size \((q-2)(q-3)\),
  exactly the number of distinct ordered differences.
- For the \(t=1\) vector graph the two dot-product equations with
  right side \(1\) have a unique solution for independent vectors
  and none for distinct proportional vectors. The \(t>1\) version
  is not \(C_4\)-free (see [the vector-graph calculation](non-deletion.md)).

In every row the bound is \(\lambda=\sqrt q\). For Bose, the squared
eigenvalues off the constants are \(1,q\): the block matrix has
eigenvalue \(q-1\) on the part-constant subspace and vanishes on its
orthogonal complement. For Ruzsa, the analogous squared values are
\(0,1,q\), omitting any whose subspace is zero: on the two
nonconstant coordinate subspaces the subtracted block eigenvalues
are \(q,q-1\), and on their common orthogonal complement both vanish.
[Tait–Timmons](https://arxiv.org/abs/1403.4489) already show that Bose
graphs embed as induced subgraphs of orthogonal polarity graphs;
the bound here uses the Bose parent size and degree directly.

## Positive deletion intervals and the remaining gaps

Each survivor loses at most one neighbor when deleting any subset
of a partition part \(C\), since two members of \(C\) cannot have
a common neighbor. Thus every \(v-|C|\le N\le v\) is attainable
with minimum degree at least \(d-2\), allowing for loop removal.
For Bose this gives \([q^2-q,q^2-1]\) with degree at least \(q-2\);
for Spence–Ruzsa it gives \([q^2-2q,q^2-q]\) with degree at
least \(q-3\). Including the Hughes–Cilleruelo interval and the
[polarity tangent deletions](polarity-gap.md#positive-range-tangent-line-deletions)
gives every integer in
\[
[q^2-3q+2,\ q^2+q+1]\qquad(q\ge3\text{ a prime power})
\]
with degree at least \(q-4\), hence deficit less than 5.
These are extra certified orders, not extra field sizes. For
consecutive prime powers \(q<r\), the two bands leave exactly
\(\max(0,r^2-q^2-3r-q)\) uncovered orders between them. This
counts gaps in the sufficient intervals, not in all possible
constructions.

Conversely, put \(k=\sqrt N\) and fix \(D\ge0\). In the table
\(q^2-2q\le v\le q^2+q+1\) and \(q-2\le d\le q+1\).
Since \(v\ge N\), \(q>k-1\). For \(2k\le q\le N/16\),
the spectral bound gives \(\delta\le (q+1)N/(q^2-2q)+\sqrt q
\le 3k/4+O(1)\), ruling out degree \(k-D\) for large \(N\).
For \(k\le q\le2k\), put \(\alpha=(d-\sqrt q)/v\); then
\(\alpha q=1+O(q^{-1/2})\) and
\[
k-\delta\ge(q-k)\bigl(\alpha(q+k)-1\bigr)+q-d+\alpha(v-q^2).
\]
For large \(N\) the coefficient is at least \(1/4\), and the
remaining terms are at least \(-4\), so \(q-k\le4(D+4)\).
Using this in the same formula, for a fixed row with
\(v=q^2+bq+O(1)\) and \(d=q+a\) the necessary window sharpens to
\[
-b/2-O_D(1/k)\le q-k\le D+a-b+O_D(k^{-1/2}).
\]
Across the table the outer window is
\([k-1/2-o(1),k+D+1+o(1)]\) in the parameter \(q\).
In particular a viable parent has \(v-N=O_D(\sqrt N)\).

Take \(N=M^2\). For any fixed width \(W\), assign two distinct
primes to each integer offset in \([-W,W]\), all primes different.
The Chinese remainder theorem gives infinitely many \(M\) with
each \(M+i\) divisible by its pair, hence not a prime power.
Taking \(W>D+2\) misses the necessary window for the union of
the listed finite-field parents. The same applies if
\(\sqrt N=M+O(1)\), by widening the interval by a constant,
including the orders used in the
[Ramsey reduction](polarity-gap.md#prime-power-gaps-force-this-method-to-miss-infinitely-many-leaf-counts).
This does not exclude \(q>N/16\), unknown planes of non-prime-power
order, or other constructions not in the table.

Bipartite \(C_4\)-free incidence families (including unitals and
generalized quadrangles) cannot reach the target at arbitrarily
large sizes: if the minimum degree is positive, a vertex on
the smaller side has neighbors that
reach at least \(\delta(\delta-1)\) distinct other vertices of
that side. Thus \(\delta(\delta-1)\le\lfloor N/2\rfloor-1\)
for such graphs and all their subgraphs of order \(N\ge2\).

Run the finite checks with `python3 verify_algebraic_deletions.py`
