# Elliptic semiplanes: polarities, amalgams and lifts

An elliptic semiplane here is a square incidence structure of
degree \(k\) with no repeated point or line pairs. The pairs
that lie on no common line are exactly those within parallel
classes of equal size \(b\). Let \(v\) be the size of one side.
Counting the covered pairs at a point gives \(v=k(k-1)+b\).
[Abreu–Funk–Labbate–Napolitano](https://combinatorialpress.com/ars-articles/volume-088-ars-articles/a-0-1-matrix-framework-for-elliptic-semiplanes/)
give finite-field models; the
[2022 configuration paper](https://arxiv.org/abs/2104.04880)
lists Baker's and Mathon's semiplanes as the known exceptions
to the construction by deleting a closed Baer subset of a
projective plane (allowing the empty subset). This is not a
classification of all semiplanes. Mathon's has
\((v,k,b)=(135,12,3)\); the spectral bound below applies if
it admits a polarity. The polarity computation here is only
for Baker's example.

## Quotient by a polarity

A polarity is an incidence-preserving involution swapping
the sides of the incidence graph. Label each line by its polar
point. The resulting looped adjacency matrix \(A\) is symmetric,
with row sum \(k\). Writing \(B\) for the block-diagonal all-ones
matrix on the parallel classes, one has
\[
A^2=kI+J-B.
\]
The diagonal counts \(k\) incidences, and each off-diagonal entry
is the number of common lines. On vectors summing to zero within
each class the square acts by \(k\); on class-constant vectors
orthogonal to \(\mathbf 1\) it acts by \(k-b\). In particular
\(b\le k\) for more than one class, and \(|\lambda|\le\sqrt k\)
off the constant vector. Removing loops gives a simple
\(C_4\)-free graph of minimum degree at least \(k-1\).

For a retained set \(S\) of size \(N\), with \(c_i\) retained
points in class \(i\), the same identity gives the exact moment
\[
\sum_x |N_A(x)\cap S|^2=kN+N^2-\sum_i c_i^2.
\]
The constant/nonconstant decomposition of \(\mathbf1_S\) gives
\[
\delta(G[S])\le kN/v+\sqrt k(1-N/v).
\]
This uses only the incidence axioms, not extension of the
polarity to a plane. It also applies to subgraphs of the deletion.

Put \(s=\sqrt N\). Since \(k^2-k+1\le v\le k^2\), necessarily
\(k\ge s\). If \(2s\le k\le N/16\), the bound is at most
\(3s/4+O(1)\). Otherwise, for \(s\le k\le2s\), put
\(\alpha=(k-\sqrt k)/v\). Then
\[
s-\delta(G[S])\ge(k-s)(\alpha(k+s)-1)+\alpha(v-k^2).
\]
The coefficient is bounded below by \(1/4\) for large \(s\);
the last term is bounded below by \(-2\). Thus attaining
\(\delta\ge s-D\) forces \(k=s+O_D(1)\) in the stated size range.

The classical biaffine/type C semiplane has
\((v,k,b)=(q^2,q,q)\); one symmetric model joins
\((x,y),(m,c)\) when \(y+c=xm\). Type L has
\((q^2-1,q,q-1)\), with a symmetric model on nonzero vectors
given by dot product \(1\). Both are already in the
[finite-field bands](algebraic-deletions.md). Removing a Baer
subplane from a plane of square order \(q\) has parameters
\((q^2-\sqrt q,q,q-\sqrt q)\), so the same deletion bound holds
for any polarity of that incidence structure. The full affine
plane is not square: it has \(q^2\) points and \(q(q+1)\) lines.
The known finite-field cases above do not remove the
[CRT obstruction](polarity-gap.md#prime-power-gaps-force-this-method-to-miss-infinitely-many-leaf-counts)
to finding a prime power within bounded distance of \(\sqrt N\).
The argument does not rule out unknown non-prime-power parents,
nor does it address \(k>N/16\).

## Baker's semiplane at order 45

[Baker's example](https://doi.org/10.1016/0097-3165(78)90082-1)
has \((v,k,b)=(45,7,3)\) and is the incidence structure of the
[unique \((7,6)\)-cage](https://doi.org/10.1002/jgt.3190050105).
Its semiplane order is \(k-1=6\), not a prime power. From
[the published adjacency list](https://jaanos.github.io/tables/graphs/cages/cage-k7.g6.dr),
nauty and group enumeration give 378 polarities in two
conjugacy classes:

| Class size | Absolute points (loops) | Edges after loop deletion |
|---:|---:|---:|
| 315 | 7 | 154 |
| 63 | 15 | 150 |

The two simple quotients are \(C_4\)-free of minimum degree 6,
attaining the known \(h(45)\). Baker supplies a finite example,
not an infinite family, and 45 is already in the existing
finite-field bands. To verify the forms and incidence spectra:

    curl -fLO https://jaanos.github.io/tables/graphs/cages/cage-k7.g6.dr
    python3 verify_semiplanes.py cage-k7.g6.dr

## Why incidence amalgams still lose a constant factor

Return to the bipartite incidence graph with two sides of size
\(v\). Its bipartite incidence matrix \(M\) has
\(MM^\top=kI+J-B\), so its nonconstant singular norm is at most
\(\sqrt k\). If \(s_1,s_2\) vertices are retained from the two
sides, mixing bounds their cross-edges by
\(ks_1s_2/v+\sqrt{k s_1s_2}\).
Suppose the only extra edges are within individual parallel
classes, as in the standard C/L amalgams. Each induced class
graph is \(C_4\)-free on at most \(k\) vertices and has average
degree at most \(\sqrt k+1/2\) by pair counting. Therefore for
\(N=s_1+s_2\), even with triangles allowed and arbitrary choices
of deletion and class edges,
\[
\delta\le \frac{kN}{2v}+2\sqrt k+1/2.
\]
Here \(N\le2v\) and \(v=k^2+O(k)\); the first term divided by
\(\sqrt N\) is at most \(1/\sqrt2+o(1)\). Hence if \(k=o(N)\),
this entire deletion-and-amalgamation route is asymptotically
below the square-root leading term. This bound does not apply
to rewiring that adds arbitrary edges between different classes.

## Near-Moore parents and voltage lifts

For a \(k\)-regular graph of girth at least five and order
\(v=k^2+1+r\), let \(E\) join pairs at distance greater than two
(including pairs in different components). Radius-two counting
makes \(E\) \(r\)-regular, and
\(A^2+A=(k-1)I+J-E\). A nonconstant eigenvalue \(\lambda\)
satisfies \(\lambda^2+\lambda\le k-1+r\), hence
\(\lambda\le\sqrt{k+r}\). If \(r\le Ck\), the retained-set
bound becomes \(kN/v+\sqrt{(1+C)k}(1-N/v)\). The same argument
as above forces \(k=\sqrt N+O_D(1)\) to reach
\(\delta\ge\sqrt N-D\), with cutoff \(k\le N/(16(1+C))\).
This constrains deletions if such near-Moore parents exist; it
does not preclude parents at new degrees.

An ordinary \(t\)-sheeted voltage cover of a simple
\(C_4\)-free base of order \(v\) preserves minimum degree,
which is at most \((1+\sqrt{4v-3})/2\) by two-step counting.
For \(t\ge2\) the full cover therefore has degree at most
\(\sqrt{N/t}+1/2\) at \(N=tv\). Covers of bases that *do*
contain four-cycles are not covered by this bound: a
nonidentity voltage on a short closed walk can prevent it
from lifting to a short cycle.

For example, consider the more structured symmetric matching
model with \(m\) fibres of size \(r\), indexed internally by an
abelian group of order \(r\). A vertex \((i,a)\) has one neighbor
in each fibre \(j\), with label \(c_{ij}-a\) and \(c_{ij}=c_{ji}\);
loops are allowed. Requiring at most one common neighbor in
the **looped** graph means that for every \(i\ne j\) the
differences \(c_{i\ell}-c_{j\ell}\) are distinct as \(\ell\)
varies, so \(m\le r\). At \(m=r\) they exhaust the label group:
the missed pairs are exactly the equal-size fibres of the
[square completion lemma](partial-planes.md). Thus the square
case of this stronger matching model yields a polarity of a
plane. This does not exclude models with missing matchings or
those that only satisfy the codegree condition after loops are
removed.
