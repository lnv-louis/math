# When a neighborhood geometry forces a polarity parent

For a \(C_4\)-free graph of minimum degree at least two, its open
neighborhoods are distinct lines on its vertex set. Two points
lie on at most one line, and two lines meet in at most one point.
Symmetry of incidence gives a polarity of this **partial** geometry.
Its leave is the graph of point pairs on no line, with
\[
e(\text{leave})=\binom N2-\sum_v\binom{d(v)}2.
\]
Thus \(\delta\ge\sqrt N-D\) gives \(e(\text{leave})=O_D(N^{3/2})\);
it does not imply all pairs are covered, or specify the structure
of the uncovered pairs.

## Why linear-space theorems do not apply directly

De Bruijn–Erdős and [Totten's classification](https://doi.org/10.4153/CJM-1976-034-0)
(see also [Fowler](https://doi.org/10.7907/d8gp-ka37)) require
**exactly** one line per pair. Totten bounds the squared excess
of lines over points by the number of points.
[McCarthy–Vanstone](https://doi.org/10.1016/0012-365x(77)90120-0)
also start with all pairs covered, plus constant point replication
and quantitative hypotheses. Adding each uncovered pair as a new
two-point line makes a full linear space, but can add far more
than \(O(\sqrt N)\) lines and need not preserve constant replication
or the natural point-line correspondence. [Bruck's completion
theorem](https://doi.org/10.2140/pjm.1963.13.421) starts instead
with a net: \(q^2\) points and entire parallel classes of \(q\)
lines of size \(q\); a bounded number of missing classes can be
completed for sufficiently large \(q\). Minimum degree alone
does not provide parallel classes.

## A structured subclass with an explicit completion

Let \(A\) be a symmetric \(0/1\) matrix of constant row sum \(q\ge2\),
allowing diagonal entries. Assume distinct rows intersect in zero
or one column, with zero intersection exactly within parts of an
equal-sized partition (for distinct rows). In either of the
following cases, \(A\) is the induced restriction of a looped
polarity graph of a projective plane of order \(q\):

1. \(q\) parts of size \(q\), so \(N=q^2\);
2. \(q+1\) parts of size \(q-1\), so \(N=q^2-1\).

These hypotheses hold for the looped planar-function and Bose
parents respectively, but do not require group coordinates.
Write \(U\) for the vertex-by-part membership matrix, so
\(A^2=qI+J-UU^{\mathsf T}\). Each neighborhood meets a part at
most once: two vertices of that part cannot have a common
neighbor. Let \(b\) be the number of parts.

- For \(b=q\), each neighborhood meets every part, so \(AU=J\).
  Take \(P=0\) (a \(b\)-by-\(b\) matrix) and \(\epsilon=1\).
- For \(b=q+1\), each neighborhood misses one part. Because
  \(A\) commutes with \(A^2\) and \(J\), it commutes with
  \(UU^{\mathsf T}\); hence \(AU\) is constant within each part.
  The quotient is symmetric by counting incidences between
  equal-sized parts. Thus \(AU=U(J-P)\) for a symmetric
  permutation matrix \(P\) recording the missed part.
  Take \(\epsilon=0\).

In both cases set
\[
M=\begin{pmatrix}
A&U&0\\
U^{\mathsf T}&P&\mathbf1\\
0&\mathbf1^{\mathsf T}&\epsilon
\end{pmatrix}.
\]
It has \(q^2+q+1\) rows, each of sum \(q+1\). The identities
above, together with \(U^{\mathsf T}U\) equal to the part size
times \(I\), give \(M^2=qI+J\). Thus any two points have a unique
common line and any two lines meet in a unique point. The
incidence sizes give a projective plane, and symmetry gives its
polarity. Discarding loops recovers the original simple graph
as an induced subgraph.

There is a difference between completing the looped incidence
and completing open neighborhoods. In the \(q^2\) case, \(M\)
has only one loop on the added vertices. [Baer's theorem](https://doi.org/10.1090/S0002-9904-1946-08506-7)
requires at least \(q+1\) absolute points, so at least \(q\) diagonal
entries of the old \(A\) must be one. In particular no simple
graph can meet the \(q^2\) case's hypotheses using only open
neighborhoods. For the looped subclass, the parent order is
exactly \(q=\sqrt N+O(1)\); for known finite-field planes, these
completions supply no new parameters in CRT prime-power gaps.

## The order-27 leave is different

The [saved witness](polarity-parents.md#the-saved-order-27-witness-in-larger-geometries)
has 24 five-point lines and three six-point lines. Its leave has
66 edges; filling these with two-point lines gives 93 lines on
27 points, not a restricted linear space. Its leave is not a
union of cliques: vertices \(9,1,15\) induce a path in the leave.
Adding a diagonal incidence at any vertex would duplicate a
covered pair because every vertex is in a triangle. This shows
why the two exact partition completions do not explain the
witness, not that it has no larger projective embedding.

Run the finite checks with `python3 verify_partial_planes.py`
