# Graveyard

## EG1 — The high-girth branch is nonvacuous

Contract edge `(69, 0)` of the 70-vertex Harries graph in its LCF
labeling, and call the resulting degree-four vertex `0`. The remaining
68 vertices are cubic and contain the path `1, …, 68`. The contracted
graph contains no cycles of lengths 3, 4, 5, 6, or 8. It witnesses that
the high-girth step's hypotheses are simultaneously satisfiable and
rules out stopping the broader noncubic reduction at lengths 4 and 8.

For the other step hypotheses, the Hamiltonian path gives connectivity, one
high-degree vertex forces every edge to touch a cubic vertex, and every
vertex has a cubic neighbor. The absence of 4-cycles bounds each common
neighbor count by one. For any vertex at most `1 + 4 + 4·3 = 17` vertices
are within distance two, and the two local order bounds follow from
`2 + 4·4 ≤ 69` and `3·4 + 2 ≤ 69`. A nonempty set closed under
adjacency into cubic vertices contains all 68 cubic vertices: it meets
their path (even if it starts at `0)), and closure propagates along it.
If the set is proper, its complement is therefore just `0`, with all
four neighbors in the set. The cubic induced subgraph has one component,
of size 68, and the degree counts satisfy `8·69 ≤ 11·68` and
`11·1 ≤ 3·69`.

This is **not** a counterexample to the step. The cycle
`(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 42, 41, 0)`
has length 16. [Lean](Contraction.lean) checks the degrees, the
short-cycle exclusions and that 16-cycle for this witness. The
remaining reduction hypotheses above are checked by the displayed
argument, not formalized.

The [bounded search](search_contractions.py) explores all 70 indexed
Hamiltonian-edge contractions of each of the Harries and Harries–Wong
graphs. For each length it extends simple paths starting at their least
vertex and checks the closing edge, so it cannot miss a cycle of that
length. All 140 contractions show the same pattern at the tested lengths;
they are not claimed to be pairwise nonisomorphic.

## EG1b — No general proof from cage evidence

[The all-edge search](search_cages.py) checks all 672 edge contractions of
the Balaban 10-cage, Harries, Harries–Wong, Balaban 11-cage and Tutte
12-cage. Each satisfies H3 and has a 16-cycle. The search checks order,
degrees, connectivity, cubic neighbors, the excluded cycle lengths,
distance-two neighborhoods, the local order bounds and degree counts
directly. A unique high-degree vertex ensures every edge touches a cubic
vertex; excluding 4-cycles gives the common-neighbor bound. The connected
cubic subgraph has at least four vertices and, together with the cubic
neighbor condition, forces every nonempty proper cubic-closed set to be
exactly the cubic vertices. The high-degree vertex then has all its
neighbors in the set.

Any edge contraction of a cubic graph of girth at least 10 and order at least
30 lands in H3's class if the remaining cubic subgraph is connected.
The contraction creates one degree-four vertex and lowers girth by at most
one. At most 17 vertices are within distance two of any vertex, the local
order bounds have left sides at most 18 and 14, and all but one of the at
least 29 vertices are cubic. A cycle avoids the contracted vertex or lifts
through one or both endpoints of the contracted edge. Thus H3 implies a
cycle of length `2^k` or `2^k + 1` (`k ≥ 2`) in every such cubic graph.
We know no proof of this statement; Markström's computation only covers
orders below 30.

The 16-cycles are longer than the girth: they cannot be found within the
tree-like neighborhood guaranteed by girth alone around the degree-four
vertex. This does not rule out larger neighborhoods that already contain
cycles. Liu–Montgomery requires large average degree, whereas every
high-degree vertex in H3 attaches only to cubic vertices and every cubic
vertex has a cubic neighbor. With `c` cubic vertices, the degree sum is
at most `5c < 5n`.

H3 was neither proved nor refuted; no Left to Solve submission.
