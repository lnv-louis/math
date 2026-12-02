# What polarity stability can and cannot give for #552(ii)

For $N$ vertices, the complement of a graph with minimum degree at
least $N-n$ has maximum degree at most $n-1$. Thus
$R(C_4,K_{1,n})\le N$ is equivalent to nonexistence of a $C_4$-free
graph on $N$ vertices with minimum degree at least $N-n$.
For a saving $c>0$, put $N=\lfloor n+\sqrt n-c\rfloor$, $d=N-n$, and
$\rho=\sqrt n-c-d\in[0,1)$. The target is exactly

$$N=d^2+(2c+2\rho+1)d+(c+\rho)^2,\qquad \delta(G)\ge d.$$

The two-step count only gives $N\ge d(d-1)+1$. An edge-based proof
would need $\operatorname{ex}(N,C_4)<Nd/2$. For fixed $c$,

$$ Nd/2=\tfrac12 N^{3/2}-(c/2+\rho/2+1/4)N+O_c(\sqrt N). $$

## Known stability regimes

* Brown and Erdős–Rényi–Sós give the polarity lower construction at
  $N=q^2+q+1$. [Füredi](https://www.renyi.hu/~furedi/PUBS3/furedi_148_C4-free_JCTB1996.pdf)
  gives the upper bound $M_q=q(q+1)^2/2$ there for $q\ge14$,
  extending his [1983 even-order result](https://doi.org/10.1016/0095-8956(83)90018-7).
  Füredi's [1988 manuscript](https://www.renyi.hu/~furedi/) (listed as
  148c) gives the extremal characterization for sufficiently large
  $q$. It does not apply to arbitrary graphs with minimum degree near
  $q$.
* [He–Ma–Yang, Theorem 3.1](https://arxiv.org/html/1912.00986#S3.Thmthm1):
  for any fixed $0<a<1$ and all sufficiently large even $q$, a
  $C_4$-free graph on $q^2+q+1$ vertices with at least $M_q-aq/2$
  edges extends by adding edges to a unique polarity graph of order
  $q$. Their own example at $M_q-q+1$ has a degree-1 vertex and does
  not answer the high-minimum-degree question.
* At $q^2+q$ for even $q$,
  [Firke–Kosek–Nash–Williford](https://arxiv.org/abs/1201.4912) give
  $\operatorname{ex}(q^2+q,C_4)\le M_q-q$. The [Sun
  preprint](https://hexagonmath.org/pdf/2611.00176v1) claims completion
  to a one-point deletion of an orthogonal polarity graph at
  $M_q-q-b$ edges for even $q\ge 10^{18}(b+1)^{16}$. Neither is
  a stability statement at an edge deficit proportional to $N$.
* [Ma–Yang](https://arxiv.org/abs/2107.11601), Theorems 1.2, 1.3 and
  1.5, sharpen the edge bound between plane orders. Their
  positive-density estimate can subtract $\epsilon N$ from
  $N^{3/2}/2+N/4$ with $\epsilon<0.075$, not enough for the
  displayed edge test even for $c=0$. The local bounds are likewise
  above $N^{3/2}/2-N/4$ at leading linear order: on the deletion
  side Theorem 1.3 subtracts $0.92rq$ from $M_q$ for $r\le0.01q$;
  on the addition side Theorem 1.5 has upper bound at least
  $N(q+1)/2$ for $r\le0.6q$.

In particular, take an integer $k\ge1$ and put
$n=q^2+k+1$. For large $q$, the saving-$k$ test is
$N=q^2+q+1$, $d=q-k$. The minimum-degree promise alone gives only
$e(G)\ge N(q-k)/2$, below the He–Ma–Yang threshold by a quadratic
amount: $M_q-N(q-k)/2=(q^2+kN)/2$. Neither taking $q$ even nor
choosing a $q$ with no plane bridges this gap.

The standard incidence graphs of generalized polygons do not
provide witnesses at the target density. A bipartite $C_4$-free
graph of minimum degree $d\ge1$ needs at least $1+d(d-1)$ vertices
in **each** part, by disjoint two-step neighbourhoods. This
obstruction applies to incidence graphs, not to arbitrary quotients
or other nonbipartite constructions.

## Counterexamples to same-order completion

Let $r=7^{6j+1}$ and $q=r-1$. Then $q\equiv2\pmod4$ and
$q\equiv6\pmod9$; in particular $q$ is not a sum of two squares.
[Bruck–Ryser](https://www.erdosproblems.com/723) rules out a plane
of order $q$. Nevertheless in the polarity graph of
$\mathrm{PG}(2,r)$ take two pencil lines through an absolute point,
including its polar line. They contain $2r+1$ points. Delete $2r$
of those points, including both poles. By the
[pencil argument](ENVELOPE.md#a-pencil-deletion-bound), at most two
neighbours of each surviving vertex were removed. The result has
$r^2-r+1=q^2+q+1$ vertices and minimum degree at least $r-2=q-1$.
For every fixed $k\ge1$ it satisfies the saving-$k$ witness
requirements at $n=q^2+k+1$ for all sufficiently large $j$.
Thus an exact-order completion theorem at this minimum degree is
false, even at infinitely many even orders known not to admit
planes. This example comes from a plane one order larger, so it
does not refute completion to a nearby plane.

## A sufficient localized statement

It would suffice to establish the following for every integer
$k\ge1$: there is a finite $B(k)$ such that for all sufficiently
large even $q$, any $C_4$-free graph on $q^2+q+1$ vertices with
minimum degree at least $q-k$ embeds into a polarity graph of
**prime-power** order $r\le q+B(k)$. Vertex count already forces
$r\ge q$. For any fixed $B(k)$, infinitely many even $q$ have no
prime power in $[q,q+B(k)]$: prescribe two distinct odd prime
divisors for each $q+i$ using disjoint primes and the Chinese
remainder theorem. Such $q$ would then supply infinitely many
savings of size $k$. It would also suffice to prove completion to
arbitrary plane orders in that window and independently exclude
planes admitting polarities throughout infinitely many such windows.

These alternatives are not equivalent without additional input:
the [prime-power conjecture for finite projective planes](https://www.erdosproblems.com/723)
is open, and Bruck–Ryser alone does not rule out all orders in a
consecutive interval. The localized completion statement is not
established by the surveyed results. The counterexample shows
that $B(k)=0$ is impossible, not that all finite $B(k)$ fail.
For a finite example away from exact plane orders, the envelope peak
$n=7968$ and $c=7$ give $N=8050$ and $d=82$. An ambient plane would
need order at least 90 by vertex count; the first prime power is
97, so a prime-power completion bound $r\le d+14$ at this specific
pair would suffice. No cited theorem supplies that bound.

## The first two minimum-degree thresholds

Let $G$ have $N=q^2+q+1$ vertices, minimum degree $d\ge q-k$, and
no $C_4$. Write $d_v=\deg(v)$ and $\alpha_v=d_v-(q-k)$.
Let $D$ be the graph of pairs of distinct vertices with no common
neighbour. The pair count and its local version give

$$
e(D)=\binom N2-\sum_v\binom{d_v}{2},\qquad
\deg_D(v)+\sum_{u\sim v}\alpha_u
   =q(q+1)-d_v(q-k-1).
$$

For the second identity, the sets $B_u=N_G(u)\setminus\{v\}$ indexed
by $u\in N_G(v)$ are disjoint, and cover the vertices other than $v$
that have a common neighbour with $v$. Within each $B_u$ the edges
form a matching. After ignoring the roots $N_G(v)$, edges between
any two blocks also form a matching: a vertex other than $u$ cannot
have two neighbours in $B_u$.
[NearDesign.lean](NearDesign.lean) checks the two-step bound from
the common-neighbour hypothesis and its degree-cap arithmetic.

| $k$ | Uniform upper bound on $\deg_D(v)$ | Maximum degree cap | If $v$ attains the cap: $\deg_D(v)+\sum_{u\sim v}\alpha_u$ |
| ---: | ---: | ---: | ---: |
| 1 | $4q-2$ | $q+3$ for $q\ge9$ | 6 |
| 2 | $6q-6$ | $q+4$ for $q\ge16$ | 12 |

Thus a vertex at the cap gives a partition of all but at most six
or twelve other vertices into its two-step blocks, with at most six
or twelve total degree excess among their roots. However, the cap
need not be attained, and the global pair count permits
$\Theta(q^3)$ uncovered pairs.

**The ambient window can be narrowed.** Suppose $G$ embeds, even
non-induced, in a polarity graph of order $r=q+a$, where $a$ is
bounded independently of $q$. The $s=a(2q+a+1)$ omitted points have
ambient degree at least $r$. Their induced graph has $O(s^{3/2})$
edges by the pair count. Since the ambient maximum degree is $r+1$,

$$2e(G)\le (r+1)(N+s)-2rs+O(s^{3/2}),\qquad
\frac{2e(G)}{N}\le q+1-a+O(q^{-1/2}).$$

Consequently $a\le k+1$ for all sufficiently large $q$; if $a=k+1$,
only $O(q^{3/2})$ vertices of $G$ can have degree strictly above
$q-k$. For $k=1,2$, any bounded-window completion result therefore
has to use orders in $[q,q+2]$ or $[q,q+3]$, respectively.

**The window cannot stop below $q+k$.** For fixed $k\ge1$, let
$r=q+k$ be a sufficiently large prime power. In the dot-product
polarity on $\mathbb P^2(\mathbb F_r)$ take $x=[0:0:1]$. Choose
$2k+1$ pairwise nonorthogonal nonabsolute points $z_i$ in
$x^\perp$. This is possible because the line has $r+1$ points,
at most two absolute points, and choosing a point excludes only
itself and its orthogonal direction in that line. Take the first
$2k$ pencil lines $xz_i$. Their poles are outside the union:
the pole of $xz_i$ lies in $x^\perp$ and is orthogonal to $z_i$,
so it is not any of the selected directions.

Delete those poles and the union of the lines except for $x$, the
first $2k$ points $z_i$, and $k(k-1)$ other nonabsolute points
(available on a pencil line for large $r$). This deletes
$k(2r-k+1)$ points and leaves order $N$. A surviving vertex outside
the pencil loses at most $2k$ neighbours from the pencil and none
from the deleted poles. Each retained pencil point other than $x$
is nonabsolute and loses at most $2k+1$ neighbours, since it is on
only one selected line. The vertex $x$ loses only the $2k$ poles.
Thus $\delta(G)\ge r-2k=q-k$. The unused point $z_{2k+1}$ retains
degree $r+1$: its polar meets the pencil only at $x$, and it is
not adjacent to any removed pole. Hence no polarity graph of
order below $q+k$ can contain $G$. In particular a window ending
at $q+1$ already fails for $k=2$. This is a completion obstruction
at smaller orders, not a graph proved to be non-geometric.

**Small non-plane orders.** For even $q\ge2$, degree $q+1$ is
impossible at order $q^2+q+1$: if $\delta\ge q+1$, the two-step
count forces $(q+1)$-regularity and exactly one common neighbour
for every vertex pair. Every neighbourhood must then be a perfect
matching, which is impossible on an odd number of vertices.
The maximum minimum degrees at 43 and 111 are therefore at
most 6 and 10. Both are attained:

| $q$ | Order | Maximum minimum degree | Verified construction |
| ---: | ---: | ---: | --- |
| 6 | 43 | 6 | Delete 14 points from the order-7 polarity graph |
| 10 | 111 | 10 | Delete 22 points from the order-11 polarity graph |

The first agrees with Boza's $f(37)=44$. The second gives
$f(101)\ge112$, with the matching upper bound from Parsons'
$n=m^2+1$ refinement at $m=10$. The certificates are vertex
deletion lists found using [search_graph.py](search_graph.py).
[check_stability.py](check_stability.py) reconstructs the edges
and checks the degrees and all common-neighbour counts without
a solver:

    python3 programs/erdos552/check_stability.py

Thus not having a plane of the nominal order does not exclude
even a degree-$q$ witness at these two orders. The structure
bounds do not prove bounded-window completion for $k=1$ or $k=2$,
nor exclude all graphs on orders in prime-power gaps.

## What the cap vertex would force in a completion

For $k=1$ and $q\ge9$, suppose $v$ has degree $q+3$. Its degree alone
requires ambient order at least $q+2$. In any bounded-window
completion for sufficiently large $q$, the preceding edge count
therefore forces ambient order exactly $r=q+2$.

In such a completion, the polar line $L=v^\perp$ consists exactly
of $N_G(v)$, and none of its points are omitted. Under the polarity,
the points $u\in L$ index the pencil of lines $u^\perp$ through $v$.
Write $s_u$ for the number of omitted points on $u^\perp$, $a_u$ for
the indicator that $u$ is absolute, and $b_u$ for the number of
ambient edges from $u$ to retained vertices other than $v$ absent
from $G$. Then

$$s_u=4-\alpha_u-a_u-b_u,\qquad
\sum_{u\in L}s_u=4q+6,\qquad
\deg_D(v)=\sum_{u\in L}(a_u+b_u).$$

Indeed, $d_G(u)=r+1-a_u-s_u-b_u$; the omitted points are all
off $L$ and are counted once by the pencil. Substituting in the
local two-step identity gives the last equality. Thus every pencil
line loses at most four points, all but six lose exactly four, and
all but six of the blocks $B_u$ are the full retained part of
$u^\perp\setminus\{v\}$. This gives necessary conditions on a
completion, not the intersections of the other lines.

**Extra edges work in the opposite direction at a cap vertex.**
For any fixed $\epsilon>0$, the condition
$e(G)\ge (q-1)N/2+\epsilon q^2$ excludes bounded-window completion
in the cap case for sufficiently large $q$: the only possible
ambient order $q+2$ admits at most $(q-1)N/2+O(q^{3/2})$ edges.
This does not assert existence of a cap graph with that density.
In the absence of a cap vertex, He–Ma–Yang gives a sufficient edge
condition for same-order completion for large even $q$. Its
required surplus above $(q-1)N/2$ is $(q^2+N-aq)/2$, not a
consequence of the saving test. In fact the order-$q+1$ pencil
witnesses above have at most $qN/2+O(q^{3/2})$ edges, so the
minimum-degree test does not even force a fixed surplus
$\epsilon q^2$ for $\epsilon>1/2$ along those orders.

**An exact condition that fills the missing incidences.** If instead
all degrees are $q$ or $q+1$ and every nonadjacent pair has a common
neighbour, then $G$ is a polarity graph of order $q$ ($q\ge2$).
Indeed, $D\subseteq G$. A degree-$q$ vertex has at least $q$ missing
pairs by the two-step count, so every incident edge is missing a
common neighbour and every neighbour has degree $q+1$. For a
degree-$(q+1)$ vertex the two-step count gives precisely as many
missing pairs as it has degree-$q$ neighbours. Hence $D$ consists
exactly of edges with one degree-$q$ endpoint. Add a loop at each
degree-$q$ vertex and take the resulting neighbourhoods as lines.
Each now has size $q+1$, and every pair of points is on exactly
one line: loops add one incidence precisely on each pair in $D$.
Symmetry gives the dual intersection axiom and the polarity.
Two different lines, with two points chosen off their intersection
on each, give four points with no three collinear. The saving test
does not force these hypotheses, and a cap vertex violates the
degree hypothesis.

**A 43-vertex counterexample to the small-order window.** The
solver-free checker above also verifies a SAT-found graph of
minimum degree 5 and maximum degree 10, attaining the elementary
bound $\lfloor42/4\rfloor=10$. Its root of degree 10 has four
triangles and its two-step blocks cover 40 of the 42 other vertices
(only the two unmatched root neighbours are missed). Yet
the graph does not embed even non-induced into any polarity graph
of order at most 8, whose maximum degree is at most 9. This rules
out the proposed next-order host $\mathrm{PG}(2,7)$ and even the
order-$q+2$ host at $q=6$. It does not contradict the asymptotic
window bound, nor rule out larger hosts. The SAT instance fixed
the root, its four matched pairs of neighbours, and enough private
neighbours to attain degree 5 at each root neighbour; no
enumeration of isomorphism classes is needed for the obstruction.
