# Attack lines

| ID | Status | Statement or test |
| --- | --- | --- |
| EG1 | [Bounded result; shortcut retired](GRAVEYARD.md) | Search high-girth noncubic inputs to R2.H1.R1.H2.R1.H3. Contract each Hamiltonian-cycle edge in two girth-ten cubic graphs. Check the reduction hypotheses and look for a graph with no dyadic cycle, starting at length 16. |
| EG2 | Open | For the single degree-four vertex case, split the search into 16-cycles missing that vertex and those using it. For the second case, look for a simple 14-edge path between its neighbors after deleting the vertex. |
| EG3 | Open | Use connected cubic components and the cut closure condition to constrain how degree-four-or-higher vertices attach. Test any proposed local cycle criterion against high-girth constructions before attempting a proof. |
