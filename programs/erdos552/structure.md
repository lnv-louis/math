# Degree and saturation near the two-path bound

Let $G$ be a finite simple $C_4$-free graph of order $N$ and minimum
degree $d$. Write $e_v=\deg_G(v)-d$ and $t=N-1-d(d-1)$. Let $D$ be the
graph whose edges are pairs of distinct vertices with no common neighbor in
$G$. Then

$$
 \deg_D(v)=t-(d-1)e_v-\sum_{w\in N_G(v)}e_w.
$$

Indeed, the sets $N_G(w)\setminus\{v\}$ over $w\in N_G(v)$ are disjoint:
a repeated vertex gives a four-cycle. Their union consists of exactly the
vertices other than $v$ with a common neighbor with $v$. In particular
$t\ge0$, and if $0\le t<d-1$ the graph is $d$-regular.

**Saturation.** If $u,v$ are distinct and nonadjacent, the number of three-edge paths
from $u$ to $v$ equals $\deg_G(v)-|N_G(v)\cap N_D(u)|$. Each endpoint
$w\in N_G(v)$ of a two-edge path from $u$ has a unique such path, which
does not go through $v$ since $uv$ is a nonedge. Therefore if $d\ge1$
and $N\le d^2$, the graph is already saturated: every defect degree is at
most $t\le d-1$. At $N=d^2+1$, for $d\ge2$, an unsaturated pair must
have both endpoints and all their neighbors of degree $d$, and
$N_D(u)=N_G(v)$, $N_D(v)=N_G(u)$. In fact equality is necessary in
$d\le\deg_G(v)\le\deg_D(u)\le t=d$ and in the reversed inequality.
Neighbors of $u$ that are not in $N_D(u)$ occur in pairs (the induced
graph on $N_G(u)$ is a matching). Thus the pair has one common neighbor
if $d$ is odd and none if $d$ is even.

**Moore endpoint.** For $d\ge3$, necessarily $N\ge d(d-1)+2$.
Otherwise $t=0$, so the adjacency matrix $A$ is $d$-regular and
$A^2=(d-1)I+J$, where $J$ is the all-ones matrix. On the orthogonal
complement of the all-ones vector the eigenvalues are $\pm\sqrt{d-1}$.
Trace zero requires $d=m\sqrt{d-1}$ for an integer $m>0$, so
$\sqrt{d-1}$ is rational and hence an integer. It divides both $d$
and $d-1$, so equals $1$, a contradiction.
Equivalently, $\delta(G)\le\max(2,\lfloor(1+\sqrt{4N-7})/2\rfloor)$
for $N\ge2$. This does not give a positive deficit relative to
$\lfloor\sqrt N\rfloor$.

**Square order.** If $N=d^2$, $d\ge2$, then every vertex has degree
$d$ or $d+1$. A vertex of degree $d+1$ has defect degree zero and
only neighbors of degree $d$. Its neighborhood is perfectly matched
in $G$: each of its neighbors has a common neighbor with it, and
there cannot be two such common neighbors. Consequently $d+1$ is even
if any such vertex exists; for even $d$, $G$ is regular.

For odd $d$, let $H$ be the degree-$d+1$ vertices, $h=|H|$, and let $L$
be the other vertices. Each pair in $H$ has a unique common neighbor
in $L$, and $H$ is independent. Setting $r_v=|N_G(v)\cap H|$ for $v\in L$
gives $\sum_{v\in L}r_v=h(d+1)$ and $\sum_{v\in L}r_v^2=h(d+h)$:
the latter counts incidences and twice the pairs of high-degree neighbors.
For $h>0$, Cauchy–Schwarz implies $h(d+1)^2\le(d^2-h)(d+h)$, hence
$h^2+(3d+1)h\le d^3$.

There is a further restriction in $D[L]$: for each $u\in H$,
$N_G(u)$ is an independent set in $D[L]$ and every vertex of $L$
outside that set has exactly one neighbor in that set in $D[L]$.
Independence holds because members share $u$ in $G$. For
$v\in L\setminus N_G(u)$, each of its $d$ neighbors $w$ has
a unique common neighbor with $u$. These common neighbors are
distinct: a repetition would give two common neighbors for $v$ and
that repeated vertex, which is distinct from $v$. This accounts for
exactly $d$ members of $N_G(u)$ having a common neighbor with $v$,
leaving exactly one defect neighbor.

**A positive deficit at order 9.** Suppose $\delta(G)\ge3$ at $N=9$.
The two-path count excludes minimum degree four. The square-order
bound gives $h^2+10h\le27$, hence $h\le2$. The degree sum $27+h$
is even, so $h=1$. The unique degree-four vertex $u$ has a perfectly
matched neighborhood. Each of the four vertices outside
$\{u\}\cup N_G(u)$ has exactly one neighbor in $N_G(u)$, because it
has a unique common neighbor with $u$. These four outside vertices
all have degree three and are not adjacent to $u$, so they induce a
2-regular simple graph on four vertices, a forbidden $C_4$. Thus
$\delta(G)\le2$. The 9-cycle has minimum degree two and can be extended
to a saturated graph without reducing degrees; the exact deficit is one.

The automatic saturation and even-square regularity statements are formalized
in [Structure.lean](Structure.lean). From a Mathlib checkout at revision
`0df444a360eaa60ab8c11dca51a86af692955474` (Lean 4.33.1), run
`lake env lean /absolute/path/to/math/programs/erdos552/Structure.lean`.

## Orders 16 through 21

The Moore endpoint with $d=5$ excludes minimum degree five at all
these orders. The saturated certificates in near-extremal.tsv each
have minimum degree four, so the deficit is zero throughout. For the
orders above 17, witnesses were found by replacing two disjoint edges
with the four edges from their endpoints to one new vertex, keeping
only $C_4$-free graphs, then saturating if necessary. This is a witness
construction, not a census at those orders.

The filtered census finds one extremizer at order 16 (4-regular), and
eight at order 17 (five 4-regular and three with two vertices of degree
five and all others of degree four; the degree formula excludes degree
six). At order 21 both a 44-edge witness
and the 50-edge orthogonal polarity graph over $\mathbb{F}_4$ attain
minimum degree four, so they are not isomorphic.
