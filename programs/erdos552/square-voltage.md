# Four-cycle-free matching lifts at square orders

Put \(m\) labels in each of \(k\) fibres and put a perfect
matching between every pair of fibres (a cover of \(K_k\)).
With labels in an abelian group of order \(m\), two models for
the matching \(i\to j\) are

- translation \(x\mapsto x+a_{ij}\), with \(a_{ji}=-a_{ij}\);
- reflection \(x\mapsto a_{ij}-x\), with \(a_{ji}=a_{ij}\).

Right translation \(x\mapsto x a_{ij}\), with
\(a_{ji}=a_{ij}^{-1}\), also works over a nonabelian group.
The graph has \(N=km\) and degree \(k-1\). Any 4-cycle
projects to four distinct base vertices: a return to the
same fibre after two steps would retrace the unique matching.
Equivalently, for each pair of distinct fibres \(i,j\) the
two-step matchings through the other \(k-2\) fibres are
pairwise disjoint. This means the \(a_{ir}+a_{rj}\) (translation),
\(a_{rj}-a_{ir}\) (reflection), or \(a_{ir}a_{rj}\) (right
translation) are distinct as \(r\) ranges over \(r\ne i,j\).
This criterion removes all 4-cycles of the complete base;
no girth condition on the base itself is imposed.

## Relation to difference matrices and MOLS

In additive notation the path conditions are row-difference
conditions, with the two diagonal columns omitted separately
for each row pair. A full difference matrix requires the
differences on **all** columns to run through the group.
Developing each column by all common translates then gives an
orthogonal array of strength two: each pair of rows contains
each ordered pair exactly once. With \(k\) rows and \(m\)
columns this yields \(k-2\) mutually orthogonal Latin squares
of order \(m\) by using two rows as the grid coordinates.
The punctured condition in the search is weaker; for example,
it has solutions at six, despite the absence of even two
orthogonal Latin squares of order six.

An interpretation without group labels also gives a sharp
restriction on adding the missing degree. When \(k=m\),
suppose one adds a perfect matching *within each fibre*.
In a simple \(C_4\)-free result, exact degree \(m\) means that
each vertex in one fibre sees all \(m\) vertices of another
via the \(m\) possible middle fibres. Indeed each two-step
matching gives one endpoint, and all endpoints must be
distinct. Within a fibre no pair has a common neighbor,
since reversing a matching is forced in two steps. Thus the
codegree leave is the union of the \(m\) fibre cliques.
The [square completion lemma](partial-planes.md) forces a
projective plane of order \(m\), irrespective of the specific
group or matching labels. This rules out the degree-\(m\)
construction at \(m=6,10,14\), not arbitrary graphs on
\(m^2\) vertices (see [the order-36 counterexample](square-orders.md)).

## SAT search

The [script](square_voltage.py) normalizes matchings from fibre
0 to the identity label for translations (the map \(x\mapsto-x\)
for reflections) by changing fibre coordinates. It sorts the
remaining matchings out of fibre 1 by relabeling the other
fibres, then enforces the two-step conditions. In the table
\(D_{2r}\) denotes the dihedral group of order \(2r\).
All runs used 200,000 conflicts except the two cyclic runs at
10, which used 1,000,000. “Budget” means no conclusion.
The dihedral results use inverse voltages when traversing a
matching backwards.

| \(m=k\) | Group | Translation | Reflection |
|---:|:---|:---:|:---:|
| 6 | \(C_6\) | SAT | SAT |
| 6 | \(D_6\) | SAT | — |
| 10 | \(C_{10}\) | Budget | Budget |
| 10 | \(D_{10}\) | Budget | — |
| 12 | \(C_{12}\) | Budget | Budget |
| 12 | \(C_2\times C_6\) | Budget | Budget |
| 12 | \(D_{12}\) | Budget | — |
| 14 | \(C_{14}\) | Budget | Budget |
| 14 | \(D_{14}\) | Budget | — |
| 15 | \(C_{15}\) | Budget | Budget |

The two certified \(C_6\) assignments and the \(D_6\) assignment are in
[the witness file](square-voltage-witnesses.json), in
lexicographic order of the 15 upper-triangular pairs.
All three give 5-regular \(C_4\)-free graphs on 36 vertices with
90 edges, below the known \(h(36)=6\). No other tested
square order has a witness from these searches.
For example:

    python3 square_voltage.py 6 6 --mode translation
    python3 square_voltage.py 10 5 --mode dihedral

For each SAT answer the script builds the graph explicitly,
checks every pair's codegree, and recomputes the degree
sequence and edge count.
