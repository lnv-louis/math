# Three-path and triangle corrections at square offsets

Let $G$ be a simple $C_4$-free graph of order $N=d^2+j$ with minimum
degree at least $d$. Write $k_v=\deg_G(v)$, $e_v=k_v-d$, $m=|E(G)|$,
and let $D$ join the distinct pairs with no common neighbor in $G$.
Let $T$ count triangles, $C_5$ count unoriented five-cycles, and $Q$
count defect pairs that are nonedges of $G$. For all integer offsets $j$,

$$
 |E(D)|=\binom N2-\sum_v\binom{k_v}{2}=m-3T+Q.
$$

The first equality counts pairs with a common neighbor, which is
unique by $C_4$-freeness. The adjacent pairs not counted by $D$ are
exactly the edges in triangles, and no edge belongs to two triangles.

## Counting saturation paths

Let $P$ count unoriented simple three-edge paths whose endpoints form
a defect nonedge. Then

$$
 P=\sum_{uv\in E(G)}(k_u-1)(k_v-1)-3T
   -2\sum_{\triangle abc}(k_a+k_b+k_c-6)-5C_5.
$$

Choosing the middle edge gives the product sum, except that repeating
the same vertex at both ends contributes once per triangle edge.
A simple three-edge path cannot have adjacent endpoints, by
$C_4$-freeness. If its endpoints have a common neighbor distinct
from both internal vertices, that neighbor closes a five-cycle.
Each five-cycle contributes five such unoriented paths, one per
omitted vertex. If the common neighbor is internal instead, the path
uses two edges of a triangle and one edge leaving that triangle.
For every outgoing edge at a triangle vertex there are two choices
of the two triangle edges. The common neighbor is unique, so the
two subtractions do not overlap.

For a defect nonedge $uv$, the neighborhoods of $u$ and $v$ are
disjoint and the edges between them form a matching: a vertex
with two neighbors on the other side would produce a four-cycle.
This matching indexes the three-edge paths. If $G$ is saturated,
it is nonempty for every defect nonedge. Thus for maximum degree
$\Delta>0$,

$$
 m-3T+\left\lceil P/\Delta\right\rceil
 \ \le\ |E(D)|\ \le\ m-3T+P.
$$

Only the upper bound needs saturation. For regular graphs
$Q=N(j-1)/2+3T$, so the upper bound also bounds the five-cycle count
via the displayed formula for $P$. The five-cycle and triangle counts
are not determined by the order and degree, so this does not by itself
give an exclusion at any infinite sequence of offsets.

## Neighborhood matching and offset parity

The number of adjacent defect pairs incident with $v$ is $k_v-2T_v$,
where $T_v$ counts triangles through $v$: the induced graph on its
neighbors is a matching. Subtract this number from the
[local defect-degree identity](structure.md) to see that the number
$q_v$ of nonadjacent defect pairs incident with $v$ satisfies

$$
 q_v\equiv j-1-d e_v-\sum_{w\in N_G(v)}e_w\pmod 2.
$$

If $f$ vertices have odd right-hand side, then $Q\ge\lceil f/2\rceil$.
This gives a second lower bound $m-3T+\lceil f/2\rceil$ for $|E(D)|$.
For a regular graph at even offset $j$, every $q_v$ is odd, so
$3T\ge N(2-j)/2$ (in particular $T\ge N/3$ at the square).
Also, odd $d$ and even $j$ exclude regular graphs by the handshaking
lemma, but do not exclude irregular graphs.

For $d\ge3$ and $0\le j<d-1$, all degrees are $d$ or $d+1$:
excess two would make the local defect-degree identity negative.
Let $H$ be the $h$ vertices of degree $d+1$. For $v\in H$ the defect
degree is $j-|N_G(v)\cap H|$. It is at least one when $d$ is even,
since the odd degree of $v$ forces an unmatched neighbor in the
neighborhood matching. Thus $G[H]$ has maximum degree at most
$j-\mathbf 1_{\{d\text{ even}\}}$ when $H$ is nonempty.

In particular for even $d\ge4$ and $j=1$, $H$ is independent and each
high vertex has exactly one defect neighbor, which is adjacent in
$G$ and therefore outside $H$. Every high pair consequently has
one common low neighbor. Counting high neighbors at vertices
outside $H$, the sum of their counts is $h(d+1)$ and the sum of their
squares is $h(d+h)$. For $h>0$, Cauchy–Schwarz gives
$h(d+1)^2\le(d^2+1-h)(d+h)$, or

$$
 h^2+3dh\le d^3+d,\qquad |E(D)|=Nd/2-dh .
$$

The defect total comes from the exact pair count and also holds for
$h=0$. This supplies a quantitative defect lower bound at $j=1$;
it does not rule out minimum degree $d$ there.

Run **python3 verify_counting.py** from this directory. It tests the
identities and bounds on census certificates, polarity graphs, and
all connected $C_4$-free graphs through order 10. These results
constrain the degree distribution or triangle and five-cycle counts;
they do not force a positive minimum-degree deficit on an infinite
family.

**Obstruction at the first nontrivial even square plus one.** For
$d=4$ and $N=17$, the filtered census finds eight saturated graphs
of minimum degree four: five are regular and three have $h=2$.
The regular certificate in [near-extremal.tsv](near-extremal.tsv)
has connected defect graph, as required by the
[component quotient](spectral.md) at positive offset. The proposed
exclusion for all even $d$ is therefore false, even if restricted
to regular graphs. The examples do not decide whether such an
exclusion holds for infinitely many larger even $d$.
