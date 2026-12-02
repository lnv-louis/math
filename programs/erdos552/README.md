# Erdős 552(ii): checked results

[Summary](summary.md): what the construction lane establishes and what remains open.

- [Extremal barrier](extremal-barrier.md): exact minimum-degree reformulation and the all-order linear-error consequence.
- [Lean formalization](lean/README.md): Ramsey–minimum-degree equivalence and the skipped-order lemmas.
- [Polarity deletions](polarity-gap.md), [edge edits](edge-modification.md), and [other constructions](non-deletion.md): proofs and limitations of these approaches.
- [Published bounds](literature.md) and [Ramsey deficit data](deficit-table.csv): source-reported values, intervals, and independently checked small cases. Run `python3 deficit_table.py` to regenerate the table, or `python3 c4star_sat.py` with `python-sat` installed to reproduce the SAT checks.
- [Gap search](gap-search.md): reproducible search, verifier, [results](gap-results.csv), and graph witnesses.
- [Exact minimum degrees](min-degree.md): literature inversion, independent SAT checks, and exhaustive comparisons with the selected polarity parents.
- [Girth-five cages](girth-five.md): cage records, semiplane amalgams, and the leading-term barrier.
- [Semiplane polarities](semiplane-polarities.md): deletion and amalgamation bounds, Baker's two polarity classes, and lift limitations.
- [Even square orders](square-orders.md): degree rigidity, a noncompleting order-36 witness, a degree-11 witness at 144, and limitations at 100.
- [Square-order voltage lifts](square-voltage.md): matching-lift SAT searches and a completion obstruction to adding full fibre matchings.
- [Two degree-six graphs on 36 vertices](square-structure.md): automorphisms, leaves, a cyclic lift with double matchings, and square-grid deletions.
- [Degree-ten symmetries at 100 vertices](square-symmetry.md): fixed-point restrictions, freeness for groups of order 25, and orbit SAT.
- [Polarity parent comparison](polarity-parents.md): plane and polarity classes through order 9; the saved order-27 witness also fails to embed at plane orders 17 and classical 19, or in the collinearity graph of GQ(2,4).
- [Sidon sum graphs](sidon-sum.md): exact small abelian-group data, checked gap-order witnesses, and a conditional obstruction to the all-order route.
- [Algebraic deletions](algebraic-deletions.md): spectra, exact moments, and the remaining prime-power gaps for near-square parent families.
- [Random-greedy bounds](random-greedy.md): the uniform process stops below square-root degree; random deletion from a plane achieves the all-order leading term.
- [Partial planes](partial-planes.md): two exact polarity completions from structured uncovered pairs, and how the order-27 witness differs.
- [Witness growth](witness-growth.md): a fibre blow-up obstruction and checked triangle-covered constructions at gap orders.
