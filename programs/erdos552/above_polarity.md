# Constructions just above polarity order

## A restriction on deleting and replacing points in ER_q

Let $q$ be odd and let $G$ be the orthogonal polarity graph of
the Desarguesian plane of order $q$. Delete $t$ points, add $b>t$
vertices, and keep the subgraph on surviving old points unchanged.
Suppose the result is $C_4$-free of minimum degree at least $q-1$.
Every new vertex has at least $m=q-b$ old neighbors. Such an
old neighborhood $S$ cannot contain a pair having a surviving
old common neighbor.

Every two distinct old points have a unique common point in
the looped polarity relation, the pole of their joining line.
After deleting loops and old points, each pair in $S$ either
lies on one of the $t$ polar lines of deleted points, or is an
exceptional pair: an edge incident to an absolute point whose
loop was removed. On $S$ the exceptional pairs have maximum
degree at most two. A nonabsolute point sees at most two
absolute points on its polar line (the absolute oval is a
conic). An absolute point $a\in S$ sees at most one other
point of $S$ in the old graph, since two such points would
have the surviving common neighbor $a$.

Suppose $S$ is not contained in a deleted polar line. Any such
line $L$ contains at most $t+1$ points of $S$: an outside point
of $S$ can join at most one point on $L$ via each of the other
$t-1$ lines, and at most two via exceptional pairs. If a point
of $S$ belongs to no deleted polar line then $|S|\le3$. If it
belongs to exactly one, that line contains at least $|S|-2$
points of $S$. Hence when
$m>\max(3,t+3,\binom t2)$, every point of $S$ must be on two
or more of the $t$ lines, but there are at most $\binom t2$
intersection points. This is impossible, so $S$ must lie on
a deleted polar line. If also $2m>q+2$, two new vertices cannot
use the same line: their old neighborhoods would intersect
in at least two points. There are $b>t$ new vertices and
only $t$ lines, a contradiction.

In particular **none of the replacements with $0\le t\le4$
can give minimum degree 12 at order 184** when the surviving
old edges are kept unchanged. For fixed $t$ the same argument
works at all sufficiently large odd prime powers $q$. It
does not exclude rewiring between surviving old vertices.

If instead no point is deleted and one vertex is added, an
obstruction survives even when old edges may be **deleted**
(but not added). Let $S$ be the new neighborhood, $s=|S|$,
$a$ the number of absolute points in $S$, and
$t_p=|N_G(p)\cap S|$ for each old point $p$. At most one of
these $t_p$ incidences may survive. Summing the required deletions
from the $S$ side gives $\sum_p(t_p-1)_+\le3s-a$:
each $S$ vertex gains one edge and must retain degree $q-1$.
For the same reason $t_p\le4$, and $t_p=4$ can occur only
at the $s-a$ nonabsolute points of $S$. Thus

$$
\sum_p\binom{t_p}{2}
\le \tfrac32(3s-a)+\tfrac32(s-a)=6s-3a.
$$

Every pair not counted on the left is exceptional, and an
absolute point in $S$ contributes at most $t_p\le3$ such
pairs. Hence $\binom{s}{2}\le6s$, i.e. $s\le13$. In particular
this version of insertion cannot give minimum degree $q-1$
for odd $q\ge15$. The bound does not exclude $q=13$.

In a separate bounded SAT search at 184, we freed all edges
incident to $t=0,1,2,3$ selected old points and freed 10%, 20%,
25%, or 30% of the remaining edges, with four seeds per case.
Of the 64 restricted completions, 3 were UNSAT and 61 reached
the 3,000-conflict budget. A 400,000-conflict induced-deletion
run in the 255-vertex alternating-form graph over
$\mathbb F_{16}$ likewise reached its budget. Neither search
supplies an upper bound on $\mu(184)$.

## Checked sum-graph witnesses

Another route uses a [cyclic Sidon set](https://arxiv.org/abs/1403.4489):
given marks $A\subset\mathbb Z_N$ with distinct ordered nonzero
differences, join distinct $x,y$ when $x+y\in A$. A common
neighbor of $x,y$ realizes $x-y$ as a difference of two marks;
there can be at most one. Every degree is $|A|$ or $|A|-1$.

The certificates in **above_polarity_sidon.tsv** were found by
cutting dilates of a Singer ruler of modulus 183 and testing
subsets in other moduli. They give $\mu(184)\ge11$ and
$\mu(N)\ge12$ at $N=197,199,201,203,204,205,206,208$.
All eight latter orders have $\lfloor\sqrt N\rfloor=14$, so the
degree-12 witnesses do not remove them from the screen.

The difference condition is sufficient, not necessary after
deleting edges. Starting with 13 marks found by local search,
a SAT model chose edges of the sum graph to delete while
preserving degree 12 and hitting every four-cycle. This gave
certificates at $N=188,189,191$, all of which **rule out
deficit two**. In **above_polarity_repairs.tsv**, an entry
`a:u` denotes deletion of the edge $\{u,a-u\}$ modulo $N$,
with several first endpoints grouped under a common sum.
Single seeds at $190,192,194$ were UNSAT for edge deletion
only. No 13-mark ruler or minimum-degree-12 graph was found
at 184; it remains the first candidate. These repairs do not
yet yield a general family for the gaps.

Run **python3 verify_above_polarity.py** to check the witnesses
and the order-184 polarity-graph facts used in the obstruction.
