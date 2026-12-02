# Joint quotient and voltage search at 423

The intermediate target is a graph on 141 vertices with
minimum degree 19 and maximum codegree three, not a
$C_4$-free graph: the two-path bound would require
$19\cdot18\le140$ for the latter. We search simple
47-vertex bases with one translation matching per base
edge. The base need not be fixed or circulant.

`joint_voltage_gap20.cpp` maintains, for each unordered
pair of distinct base vertices, the histogram of signed
two-path voltages. Distinct vertices in the same fiber
have no common neighbors. Every bin of the histogram is
the codegree of one orbit of unordered lifted vertex
pairs. Adding or dropping an edge updates only the
two-step paths through that edge.

- **Degree-preserving mode** keeps minimum degree at
  least 19 by changing shifts, switching two edges,
  or moving one incidence from a vertex of degree above
  19. It minimizes the sum of squared excesses of the
  histogram bins over the cap. Mode `3` uses three sheets
  and cap three; mode `9` is a direct cyclic nine-sheet
  search with cap one.
- **Cap-preserving mode** (`3-hard`) first deletes
  edges until the ternary cap holds. Each accepted state
  satisfies that cap. An addition that exceeds the cap
  can try removing an edge on a blocking two-step path;
  the entire update is rejected if any bin remains
  overfull. The search minimizes total base-degree
  deficit relative to 19.

Best labeled quotients are saved as `u v voltage`
triples. `check_joint_voltage_gap20.py` expands edges
into the actual 141- or 423-vertex graph and recomputes
degrees and codegrees from adjacency intersections,
independently of the incremental histogram. With
`--extend`, any verified ternary checkpoint that
meets both targets is passed directly to the cyclic and
product-group extension solvers in `staged_gap20.py`.
The nine-sheet result, if any, is verified independently
before saving its edge list.

The completed pilots did not achieve both intermediate
targets. Five degree-preserving ternary runs at 48 million
proposals each and two warm starts at 120 million each
reduced the best score to 245: every overfull bin on that
checkpoint has codegree four, but there are 245 such bins.
Four cap-preserving warm starts at 120 million proposals
each gave a best base-degree deficit of 81 (minimum
degree 16 and maximum codegree three in the lift).
Thus no intermediate reached the extension solver.
The direct cyclic nine-sheet pilot at 48 million proposals
retained minimum degree 19 but had 1,168 overfull bins
and maximum codegree three. These are budget-limited
results for simple bases, not exclusions.
