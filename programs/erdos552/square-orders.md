# Minimum degree at even square orders

| \(N\) | Checked interval for \(h(N)\) | Witness |
|---:|---:|---|
| 36 | \(6\) | [Boza's reported graph](https://houseofgraphs.org/graphs/56942) |
| 100 | \(9\)–\(10\) | 100 retained vertices of \(\mathrm{PG}(2,11)\)'s polarity graph |
| 144 | \(11\)–\(12\) | 144 retained vertices of \(\mathrm{PG}(2,13)\)'s polarity graph |

The reproducible retained sets are in
[\(\boldsymbol{N=100}\)](extend_min_degree.py) and
[\(\boldsymbol{N=144}\)](square_degree.py). The latter was found
by SAT and has 833 edges with degree counts \(11^{82},12^{42},13^{20}\).
The verification uses only the retained vertex labels and the incidence
rule, not the SAT solver's result.

## What counting forces

Let \(m\) be even and suppose a \(C_4\)-free graph on \(m^2\)
vertices has minimum degree at least \(m\).
At every vertex \(u\) the sets \(N(v)\setminus\{u\}\), for
\(v\in N(u)\), are disjoint. This gives
\(d(u)(m-1)\le m^2-1\), hence \(d(u)\le m+1\).
Equality would make those sets partition the other vertices,
including \(N(u)\). Thus the graph induced by \(N(u)\) would
be a perfect matching (it already has maximum degree one).
Since \(m+1\) is odd, equality is impossible. In particular
the graph must be \(m\)-regular and \(h(m^2)\le m\).

The codegree leave \(L\), whose edges are precisely the pairs
with no common neighbor, is \((m-1)\)-regular and satisfies
\[
A^2=mI+J-L.
\]
In particular \(A\) and \(L\) commute, and the nonconstant
adjacency eigenvalues satisfy \(1\le\lambda^2\le2m-1\).
If the leave is a union of cliques, they each have size \(m\)
and the [square completion lemma](partial-planes.md) gives a
projective plane of order \(m\) with a polarity. Hence that
leave is impossible at \(m=6\) by [Bruck–Ryser](https://doi.org/10.4153/cjm-1949-009-2)
and at \(m=10\) by C. W. H. Lam, L. Thiel and S. Swiercz,
[*The Non-Existence of Finite Projective Planes of Order 10*](https://doi.org/10.4153/cjm-1989-049-4),
Canad. J. Math. **41** (1989), 1117–1123.
[Bright et al.](https://doi.org/10.1609/aaai.v35i5.16483) independently
checked the computational part using SAT certificates. Order 12
has no known projective plane; its nonexistence is not established.

**The clique condition is not forced by the square-order degree
condition.** The 36-vertex witness is 6-regular and its leave
contains the induced path \(1,0,2\), using the labels in the
saved edge list. This gives \(h(36)=6\) despite the absence of
an order-six plane. It does not imply that a degree-ten
witness exists, but it rules out an argument forcing completion
at all even square orders from regularity and \(C_4\)-freeness alone.

## Larger-plane embedding exclusion

The integer moment test works even for an embedding of the
neighborhood incidence structure into a plane with *different*
point and line maps. For a set \(S\) of \(N=m^2\) embedded points
in a plane of order \(q\), write \(x_\ell=|\ell\cap S|\). Then
\[
\sum_\ell x_\ell=(q+1)N,\qquad \sum_\ell x_\ell^2=qN+N^2.
\]
On the \(N\) lines used by the embedding, the sum is some
integer \(t\ge Nm\). For each such \(t\), the smallest possible
sum of squares is obtained by balancing the integer entries
inside that line set and separately balancing those outside it.
The [existing moment routine](polarity_parents.py) enumerates
these lower bounds; none meet the required second moment for:

| \(N\) | Plane orders \(q\) excluded at degree \(\sqrt N\) |
|---:|---|
| 36 | 8–25 |
| 100 | 11–84 |
| 144 | 13–125 |

Only the routine's pre-parity infeasibility test is used here
(\(Nm\) is even). Thus a hypothetical degree-ten graph at
100 does not come from incidence embedding in *any* plane
of order at most 84: orders below 10 have too few points,
order 10 does not exist, and the table excludes the rest.
An unrestricted graph need not embed in any of these planes.

## Unrestricted SAT at 100

The [search](square_degree.py) enforces degree exactly ten
and at most one common neighbor for each vertex pair. A
triangle exists: otherwise a radius-two ball would have
101 vertices. Label a vertex on a triangle as the root, fix the
matching on its ten neighbors, and label the remaining vertices
by their (at most one) attachment to that neighborhood.
The five cases, with one through five triangles at the root,
all exhausted a 10,000-conflict budget. This is neither an
UNSAT result nor evidence that the clique leave is forced.

    python3 square_degree.py
    python3 square_degree.py --sat 10 --budget 10000
