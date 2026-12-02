# Order 185

## Constructions

Deleting vertices $0,2,26$ from the [order-188 repaired sum
graph](above_polarity.md) gives a $C_4$-free graph of minimum
degree 11. The three vertices have pairwise disjoint
neighborhoods, so no survivor loses two neighbors. The
verifier **verify_above_polarity.py** checks the final degree.
No minimum-degree-12 graph was found.

An Abelian Sidon search at each host order from 186 to 200,
together with stored cyclic repairs, supplied eleven
minimum-degree-12 hosts to an induced-deletion SAT model.
All eleven were UNSAT for deletion to order 185 at degree 12.
The model uses one variable per deleted vertex, fixes the
deletion count, and at every survivor $v$ permits at most
$\deg(v)-12$ deleted neighbors. This conclusion is about the
eleven fixed hosts, not all graphs of those orders.

From $\mathrm{ER}_{13}$ with two new vertices, release all
old edges at $0$, $2$, or $4$ selected old vertices and release
15%, 25%, or 35% of the remaining edges. With two seeds per case,
all 18 bounded SAT rewiring runs reached the 3,000-conflict
budget. The released edges could be replaced by any edges
compatible with the still-fixed ones. This does not exhaust
unrestricted rewiring.

Dihedral Cayley graphs cannot supply a nearby host of minimum
degree 12. Any nonidentity rotation $a$ and reflection $r$ in
an inverse-closed generating set give two two-step paths to
$ar=ra^{-1}$, hence a four-cycle. With only rotations the
generating set is Abelian and has size at most two; with only
reflections the graph is bipartite, and degree $k$ on $2m$
vertices requires $k(k-1)\le m-1$. Thus $k\le10$ in this range.
Other nonabelian groups were not searched.

Disjoint unions and gluing at one vertex cannot reach degree
12 at this order: deleting a cut vertex leaves at least two
components of minimum degree at least 11, each of order at
least $11\cdot10+1=111$ by the two-path count. Nontrivial
blow-ups of edges with at least two copies of both ends
create a $C_4$. A less rigid construction tried five independent
37-vertex fibers, with three sum matchings over $\mathbb Z_{37}$
between each pair. Annealing penalized repeated two-step
differences within each pair of endpoint fibers. Four seeds
with 100 restarts each found no zero-cost labeling.

## Upper bound: no minimum degree 14

The [local defect identity](structure.md) with threshold 14
has slack $184-14\cdot 13=2$. One unit of excess would cost
13 at that vertex. Thus any graph with minimum degree at least
14 would be 14-regular, and its defect graph $D$ would be
2-regular (a disjoint union of cycles). For the respective
adjacency matrices, $A^2=13I+J-D$, so $A$ commutes with $D$.

The eigenvalues of $D$ are of the form $\theta=\zeta+\zeta^{-1}$
for roots of unity of order at most 185. On constants $A$ has
eigenvalue 14. On the rest of the $\theta=2$ eigenspace its
eigenvalues are $\pm\sqrt{11}$, and on the $\theta=-2$ eigenspace
they are $\pm\sqrt{15}$. In both cases the multiplicities
balance by rational conjugacy; the spaces are rational.

For $\zeta$ of order $m\ge3$, put $K=\mathbb Q(\theta)$ and
$B_m=\operatorname{Norm}_{K/\mathbb Q}(13-\theta)$. If $B_m$
is not a square, then $13-\theta$ is not a square in $K$.
On the $\theta$ eigenspace, the two possible adjacency eigenvalues
are therefore conjugate over $K$. Conjugation fixes $\theta$
and the rational matrices (equivalently, the ranks of the two
joint eigenvalue systems agree), so the multiplicities balance.

Here all the required norms are nonsquares. To compute them
exactly, write $r+r^{-1}=13$, and $T_j=r^j+r^{-j}$. The
recurrence is $T_0=2$, $T_1=13$, $T_j=13T_{j-1}-T_{j-2}$.
The product over the $m$-th roots of unity of
$13-\zeta-\zeta^{-1}=(r-\zeta)(r-\zeta^{-1})/r$ is $T_m-2$.
Grouping the factors by root order thus gives

$$
T_m-2=11\cdot15^{\mathbf 1[2\mid m]}
\prod_{d\mid m,\ d\ge3} B_d^2 .
$$

Each $B_d$ is positive because the real conjugates of $\theta$
lie in $[-2,2]$. **python3 verify_order185.py** recovers the
norms by exact division and checks nonsquareness for all
$3\le m\le185$. All nonprincipal contributions to $\operatorname{tr} A$
therefore vanish, leaving trace 14, contrary to the zero
diagonal. Consequently **$11\le\mu(185)\le13$**.

## Far vertices and bounded SAT at degrees 12 and 13

For a degree-$k$ root, write $p$ for the matching size inside
its neighborhood and $e$ for its neighbors' total excess
above $k$. The [rooted layout calculation](order184.md) gives
exactly $184-k^2+2p-e$ vertices at distance more than two.
At $k=12$, local slack 52 gives maximum degree 16, hence
$e\le48$ and at least $\max(0,2p-8)$ far vertices. In
particular $p=5$ and $p=6$ force at least two and four,
respectively. At $k=13$, slack 28 gives maximum degree 15
and hence at least $\max(0,2p-11)$ far vertices.
The prohibition on edges between paired branches and the
lower bound on their edges to the far set carry over unchanged.

Run **python3 rooted_order184.py 12 6 --order 185**
for one symmetry-broken case. All seven choices of $p$
at each of $k=12,13$ reached the 10,000-conflict limit
without a decision. The cases represent all graphs of the
corresponding minimum degree, not only rewired hosts, but
the budget stops do not rule out degree 12 or 13.
