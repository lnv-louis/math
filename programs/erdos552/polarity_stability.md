# Large partial incidence does not force polarity stability

Let $G$ be $C_4$-free of order $N=q^2+q+1+s$ and minimum
degree at least $q-1$, for fixed $s\ge0$. The distinction
below is between a *partial incidence structure*, which has
at most one line through a point pair and dually, and a
structure that embeds in a projective plane of order $q$.

## Extracting a large partial incidence structure

Take the vertices as points and use their labeled open
neighborhoods as lines. Any two points lie together on at
most one line, and two distinct lines meet in at most one
point. These are actual incidence axioms, not a statistical
approximation. A point $x$ has a common neighbor with at
least $(q-1)(q-2)$ other points: concatenate its first and
second steps, excluding the return to $x$, with no repeated
endpoint. In particular it has at most $4q+s-2$ uncovered
partners. The same bound holds for lines by symmetry.

For $q>s+8$, the maximum degree is at most $q+3$: each
neighbor of a vertex of degree $d$ contributes at least
$q-2$ different two-step endpoints, giving
$d(q-2)\le q^2+q+s$. Drop any $s$ vertex labels on both
sides and then discard up to two color classes in a
bipartite edge coloring of the incidence graph. Such a
coloring with its maximum degree many colors exists by
Kőnig's line-coloring theorem; each discarded class costs a
point or line at most one incidence. The result has exactly
$q^2+q+1$ points and the same number of lines, with every
size and replication number in $[q-3-s,q+1]$. At every
point at least $(q-3-s)(q-4-s)$ other points share a line
with it; dually the same lower bound holds at every line.
Thus one can keep $(1-o(1))$ of the labels and cover a
$1-O_s(1/q)$ fraction of partners **at each** retained
point and line. The trimming need not preserve the original
symmetry; it does not prove plane embeddability.

In fact, near-total pair coverage does not identify lines
by taking maximal cliques of the graph of covered pairs.
While every open neighborhood is a clique in that graph,
there can be points outside it paired with all its members.
The verifier counts such extensions in each witness below.

## The radial family defeats stronger conclusions

Use the [radial construction](late_deficit.md) with
$r=2^{2a}$ and $q=r-2$. Remove all nonzero vectors in three
radial lines except $s+1$ points; the resulting order is
$q^2+q+1+s$. We can leave at least one full radial line
deleted. For a surviving vertex off the three radial lines,
the original neighborhood meets each line once. Thus the
only possible vertices of degree at least $q$ are the
$s+1$ points kept on the lines or their original neighbors.
Their count is at most $(s+1)(r+1)=O_s(q)$, despite
minimum degree at least $q-1$. This rules out a general
claim that most vertices must have degree at least $q$.
The examples do not require $q$ itself to be prime power.

In fact there is **no projective plane of order $q$** in
this family. For $a\ge2$, $q\equiv14\pmod{16}$, which
is not a sum of two squares modulo 16. Since $q\equiv2
\pmod4$, Bruck–Ryser excludes a plane. Exact-order
embeddability, or closeness to an exact-order polarity,
is therefore impossible. The incidence does embed in a
plane of order $r=q+2$: map $(x,y)$ to $(x:y:1)$ and use
the polarity with bilinear form $xb+ya+zc$. On these
affine points orthogonality is exactly determinant one.
This example separates exact-order stability from stability
towards a nearby plane.

Fix a wholly deleted radial line. Each survivor had one
neighbor $p$ there, and the survivors adjacent to a given
$p$ form a clique in the **defect** graph: their only
original common neighbor was $p$. Thus $r-1$ defect cliques
partition all surviving points. A subset with every pair
covered in the original incidence has size at most $r-1$,
even using all surviving lines. Within each defect clique,
adjacency in $G$ is a matching: on the affine line
$\det(p,x)=1$ the only possible neighbor of $x$ is $x+p$.
Adding loops could cover only adjacent pairs in these
cliques. Even with arbitrary loops, a pair-complete set
therefore has size at most $2(r-1)$. The bound for points
holds for lines as well by symmetry.

There is a stronger obstruction to completing the incidence
by additions only. A missing point–line incidence $(x,y)$
can be added without creating a repeated pair if and only if
every member of $N_G(y)$ is a defect partner of $x$. Each
member that is not a defect partner yields a distinct
three-edge path from point $x$ to line $y$ in the bipartite
incidence graph. These paths are internally vertex-disjoint:
sharing either internal label on the same side would give
an existing rectangle.

In the full radial host any nonincident pair $(x,y)$,
including $x=y$, has at least $r-1$ such paths. Indeed,
for each $z\in N(x)$ not proportional to $y$, the two
independent determinant equations for a point incident to
both $z$ and $y$ have one solution. The excluded proportional
vectors contribute at most one member of $N(x)$. In the
radial deletion each of $x,y$ loses at most three neighbors,
so at least $r-7$ of these paths survive. Removing $s$
additional point labels and $s$ additional line labels
(not necessarily the same labels) spoils at most $2s$
more paths. Hence for $r>7+2s$ not even one missing
incidence can be added without first deleting incidences.
Moreover any particular addition then requires at least
$r-7-2s$ old incidences to be deleted along its blocking
paths. This argument allows arbitrary permutations of the
remaining line and point labels.

This is a failure of addition-only completion, not an
edit-distance lower bound per vertex: the deletions for one
addition can be distributed among many labels. It leaves
open other stability statements that allow simultaneous
rewiring, in particular with additional hypotheses on $q$.

## Checks on the stored graphs

The order-185 checkpoint is a near-miss with minimum
degree 10, below $q-1=12$; it tests the exact incidence
identities, not the minimum-degree hypothesis.

| Order | Vertices of degree $\ge q$ | Uncovered point pairs | Legal missing incidences, off-diagonal / diagonal | Extensions of neighborhoods as covered-pair cliques |
|---:|---:|---:|---:|---:|
| 33 | 33/33 | 63/528 | 0 / 0 | 319 |
| 45 | 45/45 | 135/990 | 0 / 0 | 373 |
| 185 | 84/185 | 3613/17020 | 128 / 11 | 812 |
| 213 | 44/213 | 5378/22578 | 0 / 0 | 38 |

The extension column counts ordered choices of a neighborhood
and an extra point. Legal missing incidences are counted
in the bipartite graph, without requiring a symmetric edit.
Even these weaker additions are blocked on the three
actual witnesses. At order 213 the check also found 15
defect cliques partitioning the points, and at least nine
blocking paths for every missing incidence.

Run `python3 -B verify_polarity_stability.py CHECKPOINT.edges`,
using the deficit-three `er13-2` checkpoint from the handoff.
The verifier also trims to the exact point and line count
and checks both sets of incidence axioms on each witness.

The missing step in [the conditional upper bound](late_deficit.md)
is therefore more specific than finding many covered pairs or
well-sized neighborhoods: it is controlling **where** the
uncovered pairs lie and how they can be repaired, with few
non-polarity old-edge incidences per point after a labeling.
The incidence axioms and the pair-count bound alone cannot
give that conclusion over the full stated range of $q$.
The counterexamples leave open whether a stability statement
is possible when $q$ is prime power and nearby plane orders
are excluded.
