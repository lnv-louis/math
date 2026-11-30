# Literature map

- [Erdős Problems #64](https://www.erdosproblems.com/64) records the exact
  conjecture and the related high-degree question. Its
  [discussion](https://www.erdosproblems.com/forum/thread/64) indexes subclass
  results and computational bounds.
- [Liu and Montgomery](https://arxiv.org/abs/2010.15802) prove the existence
  of a power-of-two cycle for sufficiently large average degree. The
  argument does not settle minimum degree three.
- Markström's bound (reported in the Erdős Problems discussion) excludes
  cubic counterexamples below order 30. This program's first
  search instead tests a structured noncubic family, without an order
  census claim.
- The [Sage graph generator](https://github.com/sagemath/sage/blob/develop/src/sage/graphs/generators/smallgraphs.py)
  gives the LCF lists for the Harries and Harries–Wong graphs used here.
  LCF labels put a Hamiltonian cycle on consecutive vertices and add the
  prescribed matching chord at each vertex.
- The [Left to Solve R2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/97320)
  separates the noncubic triangle-free case by whether it contains a
  5-cycle, a 6-cycle, or neither. EG1 targets the last,
  [R2.H1.R1.H2.R1.H3](https://lefttosolve.com/p/Erdos64.erdos_64.R2.H1.R1.H2.R1.H3).
  At selection H1, H2 and H3 had no solution in their step details and
  no open PR title contained any of those exact IDs. No matching theorem
  for the high-girth step was found in the relevant
  graph and cycle files of [openai/math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics).
