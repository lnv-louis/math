# Exact minimum-degree data

Let \(h(N)\) be the largest minimum degree of a \(C_4\)-free graph of
order \(N\). [Erdős 85](https://www.erdosproblems.com/85) uses the
forcing threshold \(h(N)+1\), not \(h(N)\).
[OEIS A006672](https://oeis.org/A006672) instead lists
\(R_n=R(C_4,K_{1,n})\) through \(n=38\). Invert this table using
\[
h(N)=N-\min\{n\ge1:R_n>N\}.
\]
The equality follows because a witness at order \(N\) has
\(\delta(G)\ge N-n\) precisely when its complement avoids \(K_{1,n}\).
OEIS and the bound \(R_{39}\ge46\) in
[Radziszowski's survey, Table IVa](https://doi.org/10.37236/21) give
exact values through \(N=45\), without assuming an exact value at
leaf count 39. The table omits the elementary \(h(1)=0\),
\(h(2)=1\), \(h(3)=2\), and \(h(4)=1\).

## Independent checks

- [Table](min-degree.csv): exact literature-derived values for
  \(5\le N\le45\), independent lower/upper search outcomes, and
  exact induced-subgraph comparisons for the smallest tested parent
  through \(N=31\). Budget exhaustion is not an upper bound.
- [SAT witnesses](min-degree-sat-witnesses.json): edge lists found
  independently of the literature graphs for every \(5\le N\le33\),
  and for \(N=44,45\). Each model was checked by recomputing degrees
  and common neighbors. UNSAT is the solver's result, not a separately
  checked proof trace.
- [Published witnesses](min-degree-hog-witnesses.json): checked the
  seven House of Graphs edge lists used by [Boza, Lemma 9](https://arxiv.org/html/2409.12770v2),
  at orders \(34,35,36,37,38,39,43\) (IDs \(53036,56941,56942,56943,56944,56945,52632\)).
  These are rechecks of public witnesses, not independently found graphs.

The finite deficit \(\sqrt N-h(N)\) is at most \(1\) for every
\(5\le N\le45\), with equality at \(N=9,25\). This does not imply
bounded deficit at arbitrary orders.

At \(N=11,16,27,29\) the exact values exceed the best induced
subgraph of the corresponding tested parent (\(q=3,4,5,5\)) by one.
In particular this is a strict comparison against **all** induced
subgraphs of each named parent, not just a greedy sample. It makes
no claim about other parent orders or polarities.

## Search method

Use a variable for each edge, forbid the three four-cycles on every
four-element vertex set, and encode degree bounds with sequential
counters. For target degree \(d\ge2\), a maximum-degree vertex \(u\)
has degree at most \(\lfloor(N-1)/(d-1)\rfloor\). Indeed the sets
\(N(v)\setminus\{u\}\) for \(v\in N(u)\) are pairwise disjoint.
The neighborhood \(N(u)\) induces a matching plus isolates (a
length-two path there creates a four-cycle through \(u\)).
Each other vertex attaches to at most one member of \(N(u)\).
Enumerate the maximum degree, matching size, and attachment-group
sizes up to relabeling, then call CaDiCaL on each resulting case.
This symmetry reduction does not assume regularity.

The induced-deletion search branches on keeping or removing a vertex.
A vertex already below the target degree must be removed because no
later deletion increases its degree. If that vertex was forced kept,
the branch is impossible. This exhausts the tested parent for each
order and target; the chosen parent is the first among \(q=2,3,4,5\)
that has enough vertices.

With python-sat installed, run:

    python3 exact_min_degree.py 5 45 --witnesses sat-witnesses.json
    for n in 23 24 25; do
        python3 exact_min_degree.py "$n" "$n" --budget 500000
    done

The second pass resolved \(N=23\)'s upper test. At \(N=24\),
the published value \(\operatorname{ex}(24,C_4)=59\)
([Lange–Livinsky–Radziszowski, Table 2](https://repository.rit.edu/article/1833))
also excludes minimum degree \(5\), which would require 60 edges.
At \(N=25\) the upper search exhausted its budget; exactness in
the table comes from the Ramsey inversion, not the SAT run.
