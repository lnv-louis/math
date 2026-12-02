# Non-deletion approaches to the prime-power gaps

Let \(h(N)\) be the maximum minimum degree of a simple \(C_4\)-free graph
on \(N\) vertices. The negation of Erdős 552(ii) is equivalent to
\(h(N)\ge\sqrt N-O(1)\) for every sufficiently large \(N\).
Indeed, if the Ramsey negation holds with \(C\) then
\(M_n=\lfloor n+\sqrt n-C\rfloor\) has a witness of minimum degree at
least \(M_n-n\ge\sqrt{M_n}-C-2\) for large \(n\). Consecutive \(M_n\)
differ by at most two, so deleting at most one vertex from the next
witness gives the claim for every \(N\), with at most one further loss.
Conversely, if \(h(N)\ge\sqrt N-D\), take \(N=\lfloor n+\sqrt n-C\rfloor\)
with \(C>D\). For large \(n\), \(N\ge n\) and \(N-n\le\sqrt n-C\);
the degree bound then supplies the Ramsey witness.
This implies \(\operatorname{ex}(N,C_4)\ge N^{3/2}/2-O(N)\) on all
orders; a bound on the average degree alone does not give the required
minimum degree at the same order.

## Obstruction: adding vertices to an intact polarity core

In a full simple projective-plane polarity graph \(P\), two distinct
vertices have a common neighbor unless their unique common neighbor
with loops retained was one of the endpoints. In particular two
nonabsolute vertices always have a common neighbor. Two absolute
vertices cannot be adjacent: each of the two endpoints would be a
common neighbor in the looped graph. Therefore
their unique looped common neighbor is also a surviving third vertex.

In a \(C_4\)-free extension of \(P\) that retains every edge, a new
vertex has at most one absolute and at most one nonabsolute neighbor
in \(P\). Any pair from the same class already has a common neighbor
in \(P\) and would create a four-cycle. In fact one cannot add edges
within \(P\) either: for nonadjacent old vertices \(u,v\), their polar
lines are distinct, and the polarity gives a bijection between points
\(a\) on \(u^\perp\) and lines \(a^\perp\) through \(u\).
Because \(u\notin v^\perp\), the intersections \(a^\perp\cap v^\perp\)
give \(q+1\) distinct points \(b\) on \(v^\perp\). At most one choice
each has \(a=u\), \(b=v\), or \(a=b\): the last coincidence requires
the unique intersection of \(u^\perp\) and \(v^\perp\). Also \(a=v\)
and \(b=u\) are excluded by nonadjacency. Thus for \(q\ge3\) there
is an old length-three path \(u,a,b,v\), which closes a four-cycle.
The extension argument needs only the two-neighbor cap, valid also
for \(q=2\).

Suppose the core has \(Q\) vertices, the extension \(N>Q\) vertices,
and the extension has minimum degree \(d\ge3\). The \(s=N-Q\)
new vertices induce a \(C_4\)-free graph of minimum degree at least
\(d-2\). Counting unordered neighbor pairs gives
\[
s\binom{d-2}{2}\le\binom{s}{2},
\qquad s\ge(d-2)(d-3)+1.
\]
If \(d\ge\sqrt N-D\), for fixed \(D\) and sufficiently large \(N\)
this implies \(Q\le(2D+5)\sqrt N-(D+2)(D+3)-1\).
Thus an intact core of order \(\omega(\sqrt N)\) cannot be enlarged
by even one vertex while keeping a constant degree deficit. This
covers gluing two intact comparable polarity graphs with a proper
overlap or with cross-edges, provided the resulting graph is larger
than its larger core. It does not constrain gluing after deleting
old edges or deleting some of the core vertices.

## Other standard templates

- **Füredi's subgroup construction.** The usual order
  \((q^2-1)/t\) construction takes nonzero vectors over \(\mathbb F_q\)
  modulo scalar multiplication by a subgroup of size \(t\mid q-1\),
  joining classes when their dot product lies in that subgroup.
  Independent classes have \(t\) common neighbors in the looped
  graph: the two independent linear equations have one solution
  per ordered pair of subgroup elements, with each orbit counted
  \(t\) times. After removing loops, \(t\ge2\) still gives a
  four-cycle whenever both vertices are nonadjacent, so e.g. take
  the classes of \((1,0)\) and \((0,1)\). Taking \(t=1\) restores
  the desired codegree but leaves the order \(q^2-1\).
- **Direct replacement of the field by \(\mathbb Z/m\mathbb Z\).**
  On unimodular pairs with adjacency \(xy'+yx'=1\), a composite
  \(m\) has a nonzero zero divisor \(a\). The vertices \((1,0)\)
  and \((1,a)\) have all \((x,1)\) with \(ax=0\) as common
  neighbors. At least two are distinct from each other and the
  original vertices. Hence this full modular graph is not \(C_4\)-free.
- **Unitals and generalized quadrangles.** A Hermitian unital's
  point/block incidence graph has minimum degree \(q+1\) and
  order \(q^3+1+q^2(q^2-q+1)\). A generalized quadrangle of order
  \((s,t)\) has an incidence graph of order \((s+t+2)(st+1)\)
  and minimum degree \(\min(s,t)+1\). Neither attains the target:
  in the balanced quadrangle case this is order \(\Theta(q^3)\)
  and degree \(\Theta(q)\), and imbalance cannot improve the
  exponent. A polarity quotient of a self-dual quadrangle only
  halves the order. In contrast the unitary polarity graph on
  **all** points of \(\mathrm{PG}(2,q^2)\) does have the desired
  degree, but it is a full projective-plane polarity graph of
  prime-power order \(q^2\), so it does not bridge the gaps.
  This does not rule out different constructions on selected
  subsets of those geometries.
- **Modular Sidon sets.** In an abelian group \(G\), let \(S\) have
  all nonzero ordered differences distinct. The sum graph
  \(u\sim v\iff u+v\in S,\ u\ne v\) is \(C_4\)-free since two
  common neighbors would repeat a difference. Its minimum
  degree is at least \(|S|-1\). Thus a cyclic Sidon set of
  size \(\sqrt N-O(1)\) for every sufficiently large modulus \(N\)
  would suffice. Singer and Bose–Chowla already include composite
  moduli, but of forms \(q^2+q+1\) and \(q^2-1\) with \(q\) a
  prime power. Merely reinterpreting their residues in a new
  modulus does not preserve directed difference uniqueness:
  the Singer set \(\{0,1,3,9\}\) modulo 13 ceases to be Sidon
  modulo 14 because \(9-1\equiv3-9\pmod {14}\). Near-optimal Sidon sets
  for arbitrary cyclic orders remain an avenue, not a construction
  obtained here.
