# Two degree-six graphs at order 36, and square-grid deletions

Luis Boza's [House of Graphs 56942](https://houseofgraphs.org/graphs/56942)
and the \(C_3\)-invariant graph encoded in [square_structure.py](square_structure.py)
are two **nonisomorphic** 6-regular \(C_4\)-free graphs on 36 vertices.
The second was found by requiring twelve free \(C_3\) orbits in an
edge-orbit SAT search. This is a lower bound of two isomorphism
classes, not a classification.

| Graph | Triangles | Codegree-leave triangles | Automorphism group | Vertex orbits |
|:---|---:|---:|:---|:---|
| Boza | 32 | 8 | \(C_3\) | eleven triples and three fixed points |
| Lift | 25 | 7 | \(S_3\) | two triples and five sextuples |

The leave consists of pairs with no common neighbor; both leaves
are 5-regular, with 90 edges and the same automorphism orders as
the respective graphs. Neither leave is a union of cliques:
that would require six \(K_6\)'s and 120 leave triangles. In
particular neither is the leave of a group-divisible neighborhood
design with equal groups of order six. The open neighborhoods
instead form symmetric \(36_6\) configurations of deficiency five,
with a point-line duality identifying each vertex with its own
neighborhood (no absolute points). Neither graph is vertex-transitive,
so neither is a Cayley graph, even over a nonabelian group.
An abelian sum graph on an even-order group always has a
fixed-point-free involution (translation by an element of order
two); Boza's graph has none, and the three involutions of the
second graph each fix two vertices. Thus neither is a full-group
abelian sum graph either.

The mechanisms can be described without a plane:

- In Boza's graph the edges outside triangles form a single
  12-cycle, with 24 other vertices isolated in the nontriangle
  edge graph. The triangle edges are partitioned into 32
  triangles, with two at each cycle vertex and three elsewhere.
  Deleting the three fixed vertices of its \(C_3\)-action removes
  six edges at each. The fixed vertices are independent: any
  fixed vertex's fixed-neighbor count is a multiple of three,
  and there are only two other fixed vertices. Each fixed vertex
  is joined to two whole triples; no triple is joined to more
  than one fixed vertex (otherwise its members would have two
  common neighbors). This gives an action with fixed vertices,
  not an ordinary regular cover.
- In the second graph, the vertices are \((i,x)\) with
  \(0\le i<12\) and \(x\in C_3\). The voltages in the
  verifier give the edges \((i,x)\sim(j,x+a)\). There is an
  internal triangle in fibre 0, and five pairs of fibres have
  *two* matchings, not just one. The pairs are disjoint as
  pairs of fibres: a double matching consumes both nonzero
  differences in the source and target fibres. Two double
  matchings at one fibre, or a double matching out of the
  internal triangle, would give two common neighbors to a
  pair in that fibre. The verifier also checks all codegrees
  between distinct fibres. This lift does not have the
  complete-base plus full internal matchings structure that
  forces plane completion.

These features explain how the examples avoid the completion
criterion; they do not give a corresponding lift for all
non-prime-power square orders.

## A separate algebraic construction in a near-square band

Over a field of order \(q=2^e\), take any \(Y,Z\subseteq\mathbb F_q\)
of size \(q-t\), \(1\le t<q\). On \(Y\times Z\) join distinct
\((y,z),(u,w)\) when \(w+z+yu=0\). Subtracting the two
common-neighbor equations gives at most one solution if the
first coordinates differ, and no solution if only the second
coordinates differ. For \(y\ne0\), the \(q\) affine neighbors
have distinct first and distinct second coordinates, so
restricting the two coordinates loses at most \(2t\).
Such a vertex has no loop. For \(y=0\), \(w=z\) for all
neighbors, so the simple degree is \(q-t-1\ge q-2t\).
Thus at \((q-t)^2\) the deficit is at most \(t\).
In particular \((2^e-1)^2\) always has deficit at most one,
even when \(2^e-1\) is not a prime power; this does not bridge
gaps with no nearby field order.

At \(q=16\), this gives degree 12 at 196 (one better than the
previous sampled deletion baseline) and degree 14 at 225
(ties the baseline). The verifier also checks degree 16 at
324 by deleting three concurrent lines and their poles from
the order-19 polarity graph, restoring four specified vertices.
The current witnesses at 100 and 144 already reach \(m-1\);
the degree-\(m\) targets there remain unresolved.
The degree-13 target at 196 and degree-17 target at 324
were not reached by the tested polarity-deletion searches.

    python3 square_structure.py
