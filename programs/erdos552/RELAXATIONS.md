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

## Four-vertex flag SDP

Add a probability for each labelled induced graph on four distinct
vertices. Impose nonnegativity, normalization, permutation invariance,
and zero mass for any graph containing a four-cycle. Thus every
four-edge $C_4$ monomial has expectation zero, including in the presence
of additional edges. The lower-order marginals give the edge, wedge,
and disjoint-edge moments in the earlier edge covariance block, and
match the corresponding edge, wedge, and triangle totals of the local
LP. We require positivity of the edge moment matrix, not that an
arbitrary candidate graph be regular.

For each fully specified triple, the expected degree of each labelled
vertex, conditional on that triple, must lie between $d$ and the degree
cap. Compute it by adding the degree inside the triple to $N-3$
times the chance of adjacency to the fourth vertex. The same
calculation bounds the conditional expected codegree of each pair
by one. These are linear constraints in the four-vertex probabilities,
written without dividing by the triple's mass.

For a pair of ordered roots, the flag of a third vertex is its two
adjacency bits to the roots. For each root adjacency $a\in\{0,1\}$,
let $P_i$ and $P_{ij}$ be the joint probabilities of root adjacency
$a$ and, respectively, flag $i$ on one free vertex or flags $i,j$
on two distinct free vertices. Put $m=N-2$. The matrix

$$ M_{ij}=m(m-1)P_{ij}+m\,\mathbf1_{i=j}P_i $$

must be positive semidefinite: it is the expectation of the outer
product of the four flag counts, weighted by the root adjacency
indicator. The diagonal term corrects the distinct-sample probabilities
to include repeat draws. This is a finite flag relaxation, not the
full order-two edge Lasserre matrix (whose entries can involve up to
eight vertices).

**Exact feasibility at $(92,9)$.** It suffices to exhibit a
triangle-free, degree-9 moment vector. On four labelled vertices its
non-induced moments, for the empty pattern, edge, wedge, two disjoint
edges, star, and path respectively, are

$$1,\quad p,\quad q,\quad r,\quad q(d-2)/(N-3),\quad q(d-1)/(N-3),$$

where $p,q,r$ are as above. All patterns containing a cycle get
moment zero. The star count comes from three neighbours of a root;
the path count is the nonbacktracking three-step count under
triangle-freeness. Inclusion–exclusion gives nonnegative induced
masses with 38 positive labelled patterns and minimum positive mass
$4/5785$. The triple degree constraints hold with equality at $d=9$.
The common-neighbour count of two nonadjacent roots has mean $36/41$
conditional on nonadjacency, below its cap of one.

In flag order $00,10,01,11$, put
$v_c=(m-2(d-a)+c,d-a-c,d-a-c,c)^T$. The two exact PSD certificates
are $M=\sum_{c=0}^1 w_c v_c v_c^T$. For nonadjacent roots the weights
are $(10/91,72/91)$, and for adjacent roots they are $(9/91,0)$.
The local LP uses the constant degree-9, triangle-free profile.
These compatible vectors certify feasibility of the stated relaxation,
not existence of a graph.

Reproduce the exact checks, including direct enumeration of the
5-cycle control:

    python3 programs/erdos552/check_flags.py
