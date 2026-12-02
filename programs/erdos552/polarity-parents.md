# Polarity parents for four small extremal orders

At \(N=11,16,29\), the optimum minimum degrees \(3,4,5\) are attained
by deletions from larger parents than the [original comparison](min-degree.md):
the standard polarities of \(\mathrm{PG}(2,4),\mathrm{PG}(2,7),
\mathrm{PG}(2,7)\), respectively. In contrast, **no projective
polarity parent of order \(q\le16\) attains degree 5 at \(N=27\)**.
This last statement concerns any 27-point subset, not just the
particular saved graph. It gives no exclusion for \(q\ge17\).

## All plane classes through order nine

Up to isomorphism the planes of orders \(2,3,4,5,7,8\) are classical,
there is no plane of order 6, and order 9 has four planes
([Lavrauw–Storme–Van de Voorde, §2.2.3](https://cage.ugent.be/~ml/LaStVa2009b.pdf);
[Lam–Kolesova–Thiel](https://doi.org/10.1016/0012-365x(91)90280-f)).
The classical representatives are the symmetric bilinear polarity
(called a pseudo-polarity in characteristic two) and, for square
field orders 4 and 9, the Hermitian polarity. This follows from the
[classification of forms inducing polarities](https://arxiv.org/html/1310.8522):
nondegenerate symmetric forms of odd dimension over a finite field
are equivalent up to scalar, there is no nonsingular alternating
form in dimension three, and nondegenerate Hermitian forms of
fixed dimension are equivalent.

The Hall plane and its dual are nonisomorphic, hence neither admits a
polarity. For the Hughes plane, enumerate the full automorphism group
of the uncoloured point–line incidence graph using nauty generators.
Exactly 936 elements swap the two sides and square to the identity;
they form two conjugacy classes with 16 and 22 absolute points,
consistent with [Room](https://doi.org/10.1017/S1446788700011277).
Conjugation by a side-swapping element gives no extra identifications:
compose it with the polarity being conjugated to get a side-preserving
conjugator. All tested parents have the checked looped incidence identity
\(A^2=qI+J\).

[Results](polarity-parents.csv) distinguish attainment by *some*
subset from embedding *the saved witness*. In particular the saved
orders 11 and 16 do embed into larger listed parents; the saved
order 29 does not embed into any parent through order 9, even
though other 29-vertex graphs attain degree 5 by deletion. The
positive certificates are [retained point lists and embeddings](polarity-parent-certificates.json).
The subset search is a SAT encoding with a conflict budget per
orbit; UNSAT is a solver result, not a separately checked proof trace.
The embedding search instead exhausts injective maps by adjacency
and nonadjacency, without a solver budget.

## An integer moment obstruction at order 27

For the indicator \(x\) of a retained set of size \(N\), write \(t=Ax\)
and \(s=\sum_{i:x_i=1}t_i\). If the loopless minimum degree is at
least \(d\), then \(s\ge Nd+(Nd\bmod2)\), because the sum of
loopless degrees is even and retained loops can only increase \(s\).
Also
\[
\sum_i t_i=(q+1)N,\qquad \sum_i t_i^2=qN+N^2,\qquad
At=q x+N\mathbf1.
\]
For \(k\) integers of total \(u=ka+b\), \(0\le b<k\), the minimum
sum of squares is \(F(k,u)=ka^2+b(2a+1)\), attained only by entries
differing by at most one. Thus
\[
F(N,s)+F(q^2+q+1-N,(q+1)N-s)\ \le\ qN+N^2.
\]

Take \(N=27,d=5\), so \(s\ge136\). For \(8\le q\le16\) the
left-hand side strictly increases with integer \(s\ge136\) in
the feasible range: the inside mean is at least \(136/27>5\)
and the outside mean is less than 3. At \(s=136\) the differences
between left and right are, in order of increasing \(q\),
\(0,0,2,12,18,20,18,12,2\). This excludes every plane of orders
10–16, whether classical or not.

For \(q=8,9\), equality forces every outside entry of \(t\) to be
at least two. The selected entries are 26 fives and one six, at
some selected vertex \(u\). So \(t\ge2\mathbf1+3x\) entrywise, and
\[
q+27=(At)_u\ge 2(q+1)+3t_u=2(q+1)+18,
\]
which fails for both orders. For \(q=5,7\) the subset search
excludes the only polarity class in each case; \(q\le4\) has too
few points and \(q=6\) has no plane.

## The saved order-27 witness in larger geometries

The [saved witness](min-degree-sat-witnesses.json) has 69 edges and
18 triangles covering all vertices. In any polarity embedding no
triangle vertex can be absolute: its loop would give two common
neighbors to it and a neighbor in the triangle. Thus an embedding
would have \(s=138\). At \(q=17\) the moment inequality gives
\(F(27,138)+F(280,348)=1192>1188=17\cdot27+27^2\).
This excludes the specific witness from **every** polarity plane
of order 17, not all degree-5 subsets of that order.

At \(q=19\), exhaustive search excludes an induced embedding
in the orthogonal polarity graph of \(\mathrm{PG}(2,19)\).
The search fixes a triangle of the witness. In the parent its
three vectors are an orthogonal basis with nonzero norms.
Ordered triangles with the same three norm square classes differ
by an isometry: rescale basis vectors to match norms, then map
one basis to the other. The four realized signatures therefore
suffice. The search tries all injective extensions, enforcing
edges and nonedges. It does not exclude hypothetical
non-Desarguesian parents at order 19 or parents of larger orders.

The witness is also **not a spanning subgraph of the collinearity
graph of \(GQ(2,4)\)**, even allowing arbitrary edge deletion.
The [standard quadrangle](https://aeb.win.tue.nl/graphs/Schlaefli.html)
has 27 points and 45 three-point lines. The check constructs it
as the nonzero isotropic vectors of a minus-type quadratic form
on \(\mathbb F_2^6\), checks the quadrangle axioms, and exhausts
edge-preserving injections. The ordered triangles form one
automorphism orbit. The quadrangle's incidence graph itself has
72 vertices and is bipartite; its unequal part sizes preclude a
point-line polarity.

There is a canonical partial linear space: use the 27 vertices
as points and their open neighborhoods as lines. The \(C_4\)-free
condition gives at most one line through any two points.
There are 24 five-point lines and three six-point lines, and
66 pairs lie on no line. This describes the witness without
identifying it with a known generalized quadrangle or giving
a projective completion.

Reproduce these checks with `python3 order27.py`
using the dependencies below.

## Saved witness symmetries

| Order | Degree multiplicities | Automorphism group order | Vertex orbit sizes |
|---:|:---|---:|:---|
| 11 | \(3^{10},4^1\) | 2 | \(1^5,2^3\) |
| 16 | \(4^{16}\) | 16 | \(8,8\) |
| 27 | \(5^{24},6^3\) | 1 | \(1^{27}\) |
| 29 | \(5^{28},6^1\) | 1 | \(1^{29}\) |

The orbit sizes are from nauty on the saved edge lists. None is
vertex-transitive, so none is a Cayley graph or a vertex-transitive
coset graph. More generally, an undirected simple Cayley graph of
an abelian group cannot be \(C_4\)-free at degree at least three:
choose generators \(a,b\) with \(b\ne \pm a\); then
\(0,a,a+b,b\) are distinct and form a four-cycle. Sum graphs
\(x+y\in S\) for Sidon sets are different from Cayley difference
graphs and do not have this obstruction.

## Reproduce

Install `python-sat` and `pynauty`, and download the
[Hall](https://ericmoorhouse.org/pub/planes/hall9.txt) and
[Hughes](https://ericmoorhouse.org/pub/planes/hughes9.txt)
incidence files from Moorhouse's catalogue. Run:

    python3 polarity_parents.py hughes9.txt hall9.txt --witnesses subsets.json
    python3 polarity_parents.py hughes9.txt hall9.txt --embeddings --witnesses embeddings.json
