# Rooted degree constraints at order 184

The [noncyclic sum graph](above_polarity.md) gives minimum degree
12. The [first late-order bound](late_order_bound.md) gives
$\mu(184)\le13$. It remains to distinguish 12 from 13.

Let $G$ have minimum degree at least $k$ and a vertex $v$ of degree
exactly $k$, with $k=12$ or $13$. The neighbors $u_i$ of $v$ induce a
matching of size $p$. Set $B_i=N(u_i)\setminus(N(v)\cup\{v\})$
and call the vertices at distance more than two from $v$ the set $F$
(including vertices in other components). The $B_i$ are disjoint;
otherwise their common member would have two common neighbors with
$v$. With $x_w=d(w)-k$ and $e=\sum_{u\sim v}x_u$,

$$
 |B_i|=k-1+x_{u_i}-\mathbf1[u_i\text{ is matched}],\quad
 |F|=183-k^2+2p-e,\quad d_D(v)=|F|+k-2p .
$$

Thus for $k=12$ the 39 residual slots in the unpaired regular case
are not a fixed number of far vertices: it is $39+2p-e$. For $k=13$
the number is $14+2p-e$. The [local and projected defect
identities](early_square_defect.md) give, with $r=51$ or $27$ respectively,

$$
(k-1)x_w+\sum_{z\sim w}x_z\le r,\qquad
\|PMP\|_F^2=184r-(2k-1)\sum_w x_w
-\frac{2}{184}\sum_w b_w^2+\frac{(\sum_w b_w)^2}{184^2},
\quad b_w=kx_w+\sum_{z\sim w}x_z-r .
$$

In particular the maximum degree is at most 16 for $k=12$, or
15 for $k=13$. For $k=12$, $e\le48$, so
$|F|\ge\max(0,2p-9)$; in particular $p=5,6$ force at least
one or three far vertices, respectively. For $k=13$, any degree-15
vertex has total neighbor excess at most 3. In the regular case the
projected squared norm is $r(184-r)$, namely 6783 or 4239.

Each $B_i$ induces a matching, and each pair of distinct
branches has a matching between them, since any vertex sees at
most one member of a branch. If $u_i,u_j$ are partners, there are
no edges from $B_i$ to $B_j$: such an edge would close a four-cycle
through $u_i,u_j$. For a paired branch $B_i$ with partner $B_j$,
the number of edges to the far set satisfies

$$
 |E(B_i,F)|\ \ge\ (|B_i|\bmod 2)
 +\sum_{\ell\notin\{i,j\}} (|B_i|-|B_\ell|)_+.
$$

Indeed, a vertex of $B_i$ has one root-neighbor edge and $k-1$
possible branch slots, including its own branch but not its
partner. Each missing slot requires a far neighbor. In particular,
when $k=13$ and $G$ is regular, each paired branch has odd size 11,
so each of the $2p$ paired branches must send an edge to $F$.
In the other direction, each far vertex must have at least as many
neighbors in $F$ as it has missing branch slots. These are restrictions
on arbitrary graphs, not assumptions of polarity geometry.

## Bounded SAT

`rooted_order184.py` uses PySAT with CaDiCaL. For a specified $k,p$,
it labels the matching first and fixes the minimum-size part of
each branch. The remaining vertices can attach to at most one
root neighbor and hence need not be far. This relabeling represents
every graph with a degree-$k$ root and that matching size, without
requiring regularity. The encoding enforces minimum degree and
branch matchings, then lazily forbids each four-cycle it finds in
a candidate. At the default 10,000-conflict budget all seven cases
at $k=13$ and both extremes $p=0,6$ at $k=12$ stopped without a
decision. A budget stop is not an upper bound. To repeat a case, run
**python3 rooted_order184.py 13 6**.
