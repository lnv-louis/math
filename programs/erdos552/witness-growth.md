# Growing from the order-27 witness

## A barrier for fibre blow-ups

Replace vertex \(i\) of a fixed base graph \(H\) by a nonempty fibre
\(V_i\). Allow edges between fibres only when the base vertices
are adjacent; within a permitted pair of fibres the edges can
be arbitrary. If distinct \(i,j\) have no common neighbor in
\(H\), no vertex of \(V_i\) can share a neighbor with a vertex
of \(V_j\) when fibres are independent. The same holds when
internal fibre edges are allowed if \(ij\) is also a nonedge.

In a \(C_4\)-free graph of minimum degree \(d\), a vertex \(x\)
reaches at least \(d(d-1)\) distinct other vertices by walks
of length two: any repeats across the neighborhoods of two
neighbors of \(x\) would form a four-cycle. Thus if \(x\in V_i\)
and \(J_i\) denotes the forbidden fibres just described, then
\[
d(d-1)\le N-1-\sum_{j\in J_i}|V_j|.
\]
This precludes a bounded square-root deficit if some forbidden
fibre has a fixed positive fraction of the new order.

For the [order-27 witness](polarity-parents.md#the-saved-order-27-witness-in-larger-geometries),
base vertex 7 has six partners with no common neighbor, five of
them nonadjacent. With equal-size fibres this gives
\(\limsup d/\sqrt N\le\sqrt{21/27}<0.882\) for independent
fibres, or \(\sqrt{22/27}<0.903\) even allowing edges within
each fibre. This rules out equal-fibre inflations of this witness
that retain its restrictions on cross-fibre edges, not other ways
to realize similar neighborhood geometries.

## Triangle-cover growth in the gaps

The witness has 18 triangles covering all 27 vertices and almost
constant degree. At each test order, initialize with either
disjoint triangles or disjoint randomly relabelled copies of the
witness. Place leftover vertices in triangles as well. In both
modes add edges until maximal, each time selecting a lowest-degree
vertex with a legal partner, then a lowest-degree legal partner
(ties randomized). The initial triangle cover is retained and all
neighborhoods form lines of a partial linear space. Growth may join
different copies by edges not allowed in the fibre blow-up above.

| Order | Best degree, triangle seeds | Best degree, witness seeds | Recorded deletion degree |
|---:|---:|---:|---:|
| 196 | 9 | 9 | 11 |
| 225 | 9 | 9 | 14 |
| 576 | 13 | 13 | 22 |
| 1156 | 17 | 17 | 30 |
| 1225 | 18 | 18 | 32 |
| 1296 | 18 | 18 | 34 |

Eight runs per mode per order are recorded in
[witness-process.csv](witness-process.csv). All 96 terminal
graphs had full triangle cover. Witness seeds improved the
best edge count at the same best minimum degree at all six
orders, relative to triangle seeds, but neither seed improved
the recorded deletion minimum degree. This is a finite search
result, not a bound on other triangle-covered constructions.

    clang++ -O3 -std=c++20 -Wall -Wextra -pedantic degree_process.cpp -o degree_process
    python3 verify_degree_process.py ./degree_process triangles witness

The verifier reconstructs each terminal graph from its edges,
checking four-cycle freeness, maximality, degrees and triangle
coverage.
