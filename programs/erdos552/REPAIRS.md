# Construction tests beyond induced deletion

The sibling ledger already audits [full-group Sidon sums and cyclic gap samples](https://github.com/lnv-louis/math/blob/d3bd503/programs/erdos552/sidon-sum.md),
[structured deletions from near-square algebraic parents](https://github.com/lnv-louis/math/blob/bbe370e/programs/erdos552/algebraic-deletions.md),
and [extensions preserving a full polarity core](https://github.com/lnv-louis/math/blob/bbe370e/programs/erdos552/non-deletion.md).
Here the base is a **smaller** plane. We omit points and add new vertices
with arbitrary incident edges, while retaining every polarity edge
between the surviving old points. The bounds also allow adding edges
between surviving points, but not removing any of their polarity edges.

## Repairing a punctured polarity graph

Start with the orthogonal polarity graph of $\mathrm{PG}(2,q)$ for odd
$q$. Omit $R$ points and introduce $t>0$ new vertices. If the result is
$C_4$-free with minimum degree $d$, put $b=d-t+1$ and let $a$ be the
largest integer with $\binom a2\le R$. Each new vertex has at least $b$
old neighbours. If

$$ b-a>\max(1,R), $$

then its old neighbours all lie on one line whose pole was omitted.
To see this, let $B$ be the set of old neighbours of a new vertex.
Any two points of $B$ whose common neighbour in the looped polarity
graph is distinct from both points must have that neighbour omitted.
The neighbour is the pole of their joining line. Distinct absolute
points are nonadjacent, and no three are collinear (they form a conic).
Thus $B$ has at most $a$ absolute points: the distinct secants between
them all require omitted poles.

The nonabsolute points of $B$ have only secants with omitted poles.
If these points were not collinear, the
de Bruijn–Erdős theorem would give at least as many secants as
points, more than $R$. In this case the point–secant incidence
matrix has full row rank: its Gram matrix is the all-ones matrix
plus a positive diagonal, since each point lies on at least two
secants and each pair lies on one.
They therefore lie on a line $\ell$ whose pole was omitted.
An absolute point of $B$ off $\ell$ could be adjacent to at most
one of these nonabsolute points, since its polar line meets $\ell$
once. The other joins to the absolute point each require a distinct
omitted pole, different from the pole of $\ell$. Together these
would again outnumber the $R$ omitted points.

The same omitted pole may serve more than one new vertex. But if
$k$ new vertices use the same line, the union of their old
neighbourhoods contains at least $kb-\binom k2$ points: take $b$
from each and subtract the pair overlaps, each at most one. Thus if
$kb-\binom k2>q+1$, each omitted pole can serve at most $k-1$ new
vertices. If additionally $t>R(k-1)$, the repair is impossible.

Apply this to $N=L(n)$ and $d=N-n$, so a witness would strictly
improve the [existing envelope](ENVELOPE.md). The script takes the
largest odd prime power with $q^2+q+1<N$ at each tested index.

| Star index $n$ | Target order $N$ | Degree $d$ | Parent $q$ | All repairs excluded with $R$ up to |
| ---: | ---: | ---: | ---: | ---: |
| 124 | 134 | 10 | 11 | 3 |
| 126 | 136 | 10 | 11 | 2 |
| 1374 | 1408 | 34 | 37 | 14 |
| 7968 | 8050 | 82 | 89 | 18 |

For example, at $n=7968$ and $R=18$ one needs $t=57$ additions,
with at least $b=26$ old neighbours each. At most $a=6$ of these
can be absolute. Four new vertices cannot use the same line
($4\cdot26-6>90$), so at most 54 new vertices are possible.
This does not rule out keeping a smaller core, deleting edges
between survivors, or starting with a larger plane.

To reproduce the three-window arithmetic audit, and optionally
try eight fixed cores just beyond the analytic bounds at $n=124,126$
(the latter command needs PySAT):

    python3 programs/erdos552/check_repairs.py
    python3 programs/erdos552/check_repairs.py --sat-seconds 20

The SAT tests preserve the induced old core exactly, a narrower
class than the theorem. UNSAT excludes only the particular core;
a timeout proves nothing. No improved envelope entry follows.

## Other construction restrictions

* **Nonabelian Cayley graphs.** Let $S=S^{-1}$ be the generators
  of a simple $C_4$-free Cayley graph on a group of size $N$, with
  $d=|S|$ and the identity excluded. The $d(d-1)$ products $st$
  with $t\ne s^{-1}$ must be distinct, since otherwise two
  distinct first steps yield two common neighbours. None is an
  involution: if $st=(st)^{-1}$ then $(t^{-1},s^{-1})$ is a
  distinct representation. Thus $d(d-1)\le N-1-I$ where $I$
  counts nonidentity involutions. In particular, ordinary Cayley
  graphs on a generalized dihedral group cannot mix a nonidentity
  rotation $r$ and a reflection $u$, since $ur=r^{-1}u$ repeats
  a two-step product. Reflections alone give a bipartite graph
  (hence $d(d-1)\le N/2-1$); rotations alone give abelian components
  of degree at most two. This does not exclude arbitrary
  nonabelian groups.
* **Matching nets.** One matching between each pair of the $t$
  classes of size $m$ defines permutations; each distinct pair
  of starting classes needs the compositions through the other
  $t-2$ classes to give different endpoints for every starting
  vertex. In the translation-sum version $x+y=c_{ij}$ over an
  abelian label group of order $m$, this is precisely that the
  differences $c_{ij}-c_{kj}$ be distinct for $j\notin\{i,k\}$.
  With no within-class edges this is also sufficient: within a
  class two vertices never share a neighbour, and for two
  different classes the compositions test every possible
  common-neighbour class. Thus $t\le m+2$; the incidence count
  alone does not provide the required compatible symmetric array.
* **Products.** The ordinary Cartesian and strong products
  contain a square whenever both factors have an edge. The
  tensor product contains a square whenever both factors
  have a vertex of degree at least two: choose two neighbours
  of a vertex in the second factor with the same first coordinate,
  and they share at least two neighbours. If one factor has
  maximum degree at most one, the nontrivial tensor components
  are bipartite double covers and do not increase degree.
  A disjoint union of at least two components of minimum degree
  $d$ needs at least $2(1+d(d-1))$ vertices.
* **Finite-field sphere graphs.** Joining points of
  $\mathbb F_q^3$ at any fixed nonzero squared distance $c$ gives a
  four-cycle for odd $q$. Write $c=a^2+b^2$ (the set of squares
  and its translate $c$ minus the squares each have size $(q+1)/2$).
  The independent vectors $u=(a,b,0)$ and $v=(-b,a,0)$ have squared
  length $c$, so $0,u,u+v,v$ is a four-cycle. This does not apply
  to a different adjacency rule or a selected subset of points.

These restrict specific construction families; none proves
nonexistence of unrestricted witnesses or changes $D(n)$.
