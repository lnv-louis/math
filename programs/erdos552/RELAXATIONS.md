# Local LP and two-edge moment tests

For a candidate $C_4$-free graph on $N$ vertices of minimum degree
at least $d$, let $h=\lfloor(N-1)/(d-1)\rfloor$ ($d\ge2$).
The LP has one nonnegative vertex-count variable per local type
$(i,(k_j)_{j=d}^h,t)$, where $i$ is the vertex degree, $k_j$ counts
its neighbours of degree $j$, and $t$ is its number of incident
triangles. The neighbourhood is a matching, so the allowed types
satisfy

$$\sum_j k_j=i,\qquad 0\le 2t\le i,\qquad
s=\sum_j(j-1)k_j\le N-1,\qquad i+s-2t\le N-1.$$

The last inequality counts the vertices at distance one or two:
$s$ counts distinct two-step endpoints, precisely $2t$ of which
are already neighbours. In the irregular identity
$A^2=J+(d-1)I-B+D$, $D_{vv}=i-d$ and $B$ records the distinct
pairs with no common neighbour. At this type the row sum of $B$
is $b=N-1-s$, so the last inequality is $b\ge i-2t$.
The LP uses these row budgets, not the spectrum of $B$.
The LP also imposes total mass $N$, equal
counts for the two orientations of every mixed-degree edge,
$\sum_i \binom i2 V_i\le\binom N2$ for the degree counts $V_i$,
and the known 459-edge cap at order 92.

**Order 92.** With $d=9$, all 92 vertices can have the formal
type with nine degree-9 neighbours and no triangles. This is
an exact feasible vector, not a graph. It leaves 10 unused
radius-two positions and 19 unused two-step endpoints per
vertex. The high-degree triangle constraints are present,
but this vector need not use any high-degree types. The LP
permits the full interval of edge counts $414$ to $459$.
The upper endpoint is feasible even with nonzero mixed-degree
incidences: take two degree-9 types with all neighbours of
degree 10, eighteen degree-10 types with one degree-9 neighbour,
and seventy-two with none, giving the degree-10 types five
triangles each. The LP does not check whether the triangle
occurrences and other local types fit together globally.

**Two-edge moment SDP.** With edge indicators indexed by
the edges of $K_N$, set the first moment to $p=d/(N-1)$ and
the second moments to $p$ on the diagonal,
$q=p(d-1)/(N-2)$ for intersecting edges, and
$r=(dp-2q)/(N-3)$ for disjoint edges. These obey the
fixed-degree linear identities, the bounds on joint Boolean
moments, and the aggregate expected common-neighbour cap
$(N-2)q\le1$. If $W$ is the vertex–edge incidence matrix of
$K_N$, the covariance matrix is

$$ (p-2q+r)I+(q-r)W^TW+(r-p^2)J. $$

The degree identities give zero on the row space of $W$;
on $\ker W$ the eigenvalue is $p-2q+r$, exactly $738/8099$ at
$(N,d)=(92,9)$. Thus the augmented moment matrix, with a
constant row and column, is positive semidefinite by the
Schur complement. This is a feasible certificate for the
specified two-edge SDP, **not** an SDP enforcing four-edge
cycle monomials or an SDP of full flag consistency.

**Small strict-saving targets.** Use $N=n+\lceil\sqrt n\rceil-1$
and $d=N-n$. Among $n\le150$, the existing lower envelope
leaves 31 targets that could still be valid upper bounds.
All 31 pass both relaxations. The LP feasibility persists
at every strict-saving target with $d\ge2$ where the
independent edge bound is at least $Nd/2$: the constant
triangle-free type passes because $d^2<n\le N-1$.
One must enforce additional consistency—not just add
more allowed types—to exclude such a vector.

Reproduce using SciPy/HiGHS for the LP; the regular LP
feasibility certificate and the SDP eigenvalue check also
use exact arithmetic:

    python3 programs/erdos552/check_relaxations.py
