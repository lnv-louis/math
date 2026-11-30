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
