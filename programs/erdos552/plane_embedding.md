# No bounded-order embedding for the late partial incidences

For fixed $s\ge1$, put $N=q^2+q+1+s$. The natural
incidence of a graph uses a point and a line for each
vertex; incidences are adjacency. An embedding here means
injective maps on points and on lines preserving existing
incidences. It need not preserve nonincidences.

## The switch obstruction

There are infinitely many $q$ with $q+1$ not a prime power
and $N$-vertex $C_4$-free graphs of minimum degree $q-1$ or
more whose natural incidences cannot embed in **any** plane
of order $k<2q-4$. This disproves a general bound
$k\le q+T(s)$, even for weak embeddings.

Use the [radial host](late_deficit.md) of order $r^2-1$,
where $r=2^{2a}$ and $q=r-2$. Delete two radial lines
of nonzero points and all but $s+1$ points of a third.
Call the remaining graph $H$. Choose two retained points
$x,y$ on the third line. Their neighborhoods are disjoint:
proportional distinct vectors have no common neighbor.
For every three-edge path $x,u,v,y$ delete its central
edge $uv$, and then add $xy$. The deleted edges form a
matching from $N_H(x)$ to $N_H(y)$, since each neighbor on
either side has at most one neighbor on the other side
by $C_4$-freeness. The matching avoids $x,y$. Every endpoint
of the matching had degree at least $r-2$: its unique
neighbor on the third line was retained. All other
vertices lose no edges to the switch. Thus the result
$G$ has minimum degree at least $r-3=q-1$. A new four-cycle
could only use $xy$, and its remaining three edges would
form a path whose central edge was deleted. The order is
$r^2-1-3(r-1)+(s+1)=N$.

In the bipartite incidence of the full radial host every
missing incidence $(a,b)$ has at least $r-1$ blocking
three-edge paths. For each line $z$ through $a$ not
proportional to $b$, the lines $z,b$ have one common point;
at most one $z$ is proportional to $b$. The paths have
distinct internal points and distinct internal lines by
the rectangle prohibition. Three radial deletions destroy
at most six of the paths, as at most three neighbors of
each endpoint are deleted.

The incidence of $G$ is saturated even allowing
nonsymmetric additions. A deleted incidence $(u,v)$ of a
matching edge is blocked by the path through $x,y$ using
the new incidence; the same holds in reverse. For an
original nonincidence $(a,b)$ still missing, removing the
matching destroys at most two paths at their outer edges.
It destroys at most two more at their central edges if
$a$ or $b$ is not $x$ or $y$: that endpoint meets each of
$N_H(x),N_H(y)$ in at most one neighbor. For the two
remaining cases $(x,x),(y,y)$ no central matching edge can
occur on a blocking path, since the two neighborhoods
are disjoint. Thus at least $r-11$ paths survive in the
worst case. This includes diagonal nonincidences.

Any weak embedding of saturated incidence must preserve
nonincidences on the old labels. For any point $u$, the
old points with no common old line with $u$ must be
partitioned by the new lines through $u$ into cliques of
the defect graph. In particular a set of such points
already paired with **one another** requires distinct new
lines through $u$. For one deleted edge $uv$ with
$u\in N_H(x)$, $v\in N_H(y)$, take
$S=N_H(v)\setminus\{u,y\}$. The blocking paths before
the switch guarantee that some such edge exists. Every
$z\in S$ lost its only common line with $u$, namely $v$,
and the new edge creates no common line for $u,z$ because
$z$ is neither $x$ nor $y$. All members of $S$ still
share the old line $v$. Thus a plane of order $k$ needs
$k+1\ge d_G(u)+|S|\ge(r-3)+(r-4)$, proving $k\ge2q-4$.

### Dropping a bounded number of labels does not suffice in general

For fixed $d$, take instead $r=q+1$ a large power of two,
and remove $r-2-s$ points from one radial line. This has
the same order $N$ and minimum degree at least $r-1$.
On a different radial line choose $h=2d+1$ disjoint pairs
of centers and perform the same switch for each pair.
The center neighborhoods are pairwise disjoint, hence the
deleted edges form one matching. No four-cycle uses two
new edges: those edges would be opposite, and there are
no other edges between centers. The minimum degree stays
at least $q-1$.

After removing at most $d$ point labels and at most $d$
line labels, one switch has all four center labels intact.
Every nonincidence already missing in the original radial
host and still missing has a surviving blocker: the bound
is $r-3-2-2h-2d$ when one endpoint is not a center, by
the same counting argument; when both endpoints are
centers of distinct switches, or equal, no central
matching edge occurs. Choose a deleted edge $uv$ in the
intact switch for which point $u$ and line $v$ have not
been removed. Its old incidence and all other surviving
deleted incidences of that switch are still blocked by
the intact centers. From the old neighborhood of $v$,
discard $u,y$, removed points, and the endpoints of other
switch matchings. The latter discard costs at most
$2(h-1)$ points, because each other center has at most
one common neighbor with $v$. The remaining points still
share line $v$, have no common old line with $u$, and
have no legal incidence addition to another old line
in any embedding. Point $u$ also has no legal addition.
The same counting yields $k\ge 2q-4-6d$. This rules out
bounded-order embedding even after any bounded deletion
of labels, though not after further discretionary edge
edits. This second example has $q+1$ a prime power.

## What the published theorems actually require

- [Beutelspacher–Metsch, *Embedding finite linear spaces
  in projective planes, II*](https://doi.org/10.1016/0012-365x(87)90098-7)
  deals with a **linear space**, every pair on exactly one
  line. For maximal point degree $k+1$ and smallest line
  $k+1-a$, the
  [published review](https://portal.mardi4nfdi.de/wiki/Embedding_finite_linear_spaces_in_projective_planes._II)
  gives the sufficient condition
  $4k>6a^4+9a^3+19a^2+8a$. This would help if one could
  cover every defect pair by new lines of lengths $q-O(1)$
  and keep maximum point degree at most $q+O(1)$: the
  resulting linear space would have bounded $a$. The
  switch obstruction rules out even the bounded degree
  requirement for such a completion in general.
- [Metsch's improved bound](https://doi.org/10.1007/bf00183025)
  also starts with a linear space; its
  [review](https://portal.mardi4nfdi.de/wiki/Item:Q1102538)
  specifies at most $k^2+k+1$ lines, at least
  $k^2+k/6+1$ points, and at most $k+1$ lines per point.
  For $k\ge q+1$ the point bound alone already fails for
  large $q$ at fixed $s$. His
  [optimal-bound paper](https://doi.org/10.1016/0012-365x(88)90080-5)
  likewise classifies **linear spaces**, including
  nonembeddable cases, not incomplete pair packings.
- [Totten](https://doi.org/10.1017/S1446788700013331)
  starts with a linear space on $k^2-k$ or $k^2-k+1$
  points, at least $k^2-k$ of point degree $k+1$, and at most
  $k^2+k-1$ lines (with exceptions at $k=4$). Neither
  complete pair coverage nor that degree concentration
  is guaranteed here.
- [Dow](https://doi.org/10.1016/0012-365X(83)90036-5),
  as stated in [Stinson, Theorem 1.1](https://doi.org/10.1017/S1446788700021728),
  extends a partial projective plane with sufficiently many
  blocks in the stricter sense: $k^2+k+1$ ground points,
  $k+1$ points per block and **every two blocks intersect**.
  Ours can have disjoint lines and variable sizes. Completing
  short lines with arbitrary dummy points does not establish
  the required intersections or ground-set size.
- [Bruck's net completion theorem](https://doi.org/10.2140/pjm.1963.13.421),
  and the [Bruen obstruction examples](https://doi.org/10.2140/pjm.1972.43.51),
  concern nets of order $k$: $k^2$ points, $k$ lines of
  size $k$ in each retained parallel class, with every
  two lines of distinct classes intersecting. Neither
  such partitions nor the net's uniform full classes
  follow from a bound on uncovered pairs.
  [Moorhouse–Williford](https://ericmoorhouse.org/pub/embedding.pdf)
  embed arbitrary finite partial linear spaces in finite
  **translation nets**, not necessarily in projective
  planes, and not with the required order bound.

Adding one 2-point line for each uncovered pair yields a
linear space but does not help with these hypotheses:
already the radial family has $\Theta(q^3)$ uncovered
pairs (almost all points have degree $q-1$), far more than
the $O(q)$ additional lines allowed at order $q+O(1)$.

## Exactly what the gap argument would imply

If a replacement theorem forced an embedding of the
**full** incidence into a plane of order at most $q+T(s)$
for all candidates in some class of parameters, then for
each such $q$ with $q\ge s+1$, absence of planes of all
orders $q+1,\ldots,q+T(s)$ would imply
$\mu(q^2+q+1+s)\le q-2$. The lower endpoint is $q+1$ by
the full point count. If only a trimmed structure with
$q^2+q+1$ points is embedded, order $q$ is possible by
size and must separately be ruled out. The counterexamples
above disprove the unrestricted replacement theorem, but
do not disprove one restricted to actual plane gaps.

- [Bruck–Ryser](https://doi.org/10.4153/cjm-1949-009-2)
  excludes $k\equiv1,2\pmod4$ if a prime $3\pmod4$ has
  odd valuation in $k$. For $T=2$ there are unconditionally
  gaps: take $q=740+1764j$; then $q\equiv0\pmod4$,
  $q+1\equiv3\pmod9$ and $q+2\equiv7\pmod{49}$.
  This also suffices for $T=1$. If $q$ must itself be a
  prime power, for $T=1$ use $q=5^{1+6j}$, for which
  $q+1\equiv2\pmod4$ and $6\pmod9$. Bruck–Ryser cannot
  certify both steps for prime-power $q$: for odd $q$ at
  least one order is outside the eligible residues, and
  for $q=2^e$ at least one is a sum of two squares
  ($q+1$ for even $e$, $q+2=2(2^{e-1}+1)$ for odd $e$).
  For $T\ge3$ every interval includes an ineligible residue,
  so Bruck–Ryser alone does not prove such gaps infinitely
  often. The [nonexistence at 10](https://doi.org/10.4153/cjm-1989-049-4)
  is an additional isolated result, not a general gap theorem.
- For any fixed $T$ there are infinitely many **prime-power
  gaps**, even following primes $q$. Choose distinct primes
  $p_i>T$ and impose $q+i\equiv p_i\pmod{p_i^2}$ for
  $1\le i\le T$. For large $q$ each $q+i$ has a prime
  factor $p_i$ to exponent one and is larger than $p_i$,
  hence is not a prime power. The Chinese remainder class
  for $q$ is coprime to its modulus, so Dirichlet gives
  infinitely many primes $q$ if desired. Converting these
  into plane gaps would follow from the open
  [prime-power conjecture for planes](https://www.erdosproblems.com/723).
  Prime-power orders themselves always have planes.

Thus no deficit-two order follows from this route as it
stands, let alone an infinite family. The weaker claim
that a candidate graph implies the *existence* of some
nearby plane, not necessarily one containing its incidence,
would suffice. These examples start from nearby plane
hosts and do not refute that weaker claim.

Run **python3 -B verify_plane_embedding.py** to check finite
switch obstructions and the congruence progression.
