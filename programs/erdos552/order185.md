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
