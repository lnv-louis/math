# When a defect graph gives a design

There are two precise ways to extract an incidence matrix. Both
require more than minimum degree, and both extra hypotheses fail
on checked non-prime-power witnesses.

## Completing a polarity order with loops

Suppose $q\ge2$, $N=q^2+q+1$, and a $C_4$-free graph $G$ has only
degrees $q,q+1$. Let $L$ be its degree-$q$ vertices. Adding a loop
at each vertex in $L$ turns the adjacency matrix into the
incidence matrix of a projective plane of order $q$ **if and only
if** $L$ is independent and every edge incident with $L$ lies in
no triangle.

For necessity, a loop creates one new common incidence for each
pair of adjacent vertices with one endpoint looped. Two loops on
an edge yield two new incidences, and a triangle on a looped edge
would give a preexisting common incidence as well. Conversely,
under the two conditions each of the $q|L|$ edges incident with
$L$ has no common neighbor and receives precisely one common
incidence after adding the loops. The exact defect count is
$q|L|$, since $N-1=q(q+1)$ and a vertex of degree $q$ contributes
$q$ fewer two-paths than one of degree $q+1$ in the pair count.
Thus all previously uncovered pairs are exactly these edges.
The resulting symmetric binary matrix has constant row and
column sums $q+1$ and pairwise row and column intersections one:
this is a symmetric $2$-$(q^2+q+1,q+1,1)$ design, a projective plane.

For $q\equiv1,2\pmod4$, the Bruck–Ryser theorem therefore applies
to a witness satisfying these extra conditions: $q$ must be a
sum of two integer squares. It does not apply to every graph of
minimum degree $q$ at this order. For example, our saturated
order-43 graph has only degrees six and seven, but has 26 edges
between degree-six vertices and triangle edges incident with
such vertices. Order six is forbidden for a projective plane
even though this minimum-degree-six graph exists.

## Quotient by defect cliques

Suppose instead that $G$ is $d$-regular on $N=d^2+j$, $d\ge3$,
and its defect graph is a union of cliques. The common clique
order is $\ell=d+j$, since the defect degree is $d+j-1$.
The same commutation argument as for the
[defect quotient](spectral.md) shows that the partition into
defect cliques is equitable. Let $B$ be its quotient, of order
$m=N/\ell$. Since the cliques have equal size, $B$ is symmetric,
has row sums $d$, and satisfies

$$
 B^2=-j I+\ell J=(d-\ell) I+\ell J .
$$

The diagonal of $B^2$ is $d$, so the sum of squares of each row
equals its sum. Its entries are nonnegative integers, hence
they all belong to $\{0,1\}$. Thus $B$ is a symmetric design
incidence matrix with constant pair intersection $\ell$
(a trivial design is possible when $m=d+1$). When $\ell=1$ it
would be a projective-plane design of order $d-1$, but this is the
already excluded Moore endpoint. In general $\ell$ is not one.

Because $m>1$, the quotient square on nonconstants forces $j\le0$.
If $j=0$, then $B=J$ and each clique has order $d$.
Each vertex then has exactly one edge inside its clique. All
such edges lie in no triangle, and no edge between cliques can
lie outside triangles. Thus $d$ is odd by neighborhood matching
parity, but a clique of odd order cannot induce a perfect
matching in $G$. Consequently $j<0$.

More generally the diagonal of $B$ is zero for even $d$ and one
for odd $d$, by the same triangle parity. Its nonprincipal trace
is therefore $-d$ or $m-d$, respectively. Both are nonzero
($m>d$ for $j<0$). The nonprincipal eigenvalues square to $-j$,
so $\sqrt{-j}$ must be integral and divide the respective
nonprincipal trace. For odd $d$, the action of $A$ on the
orthogonal complement of the clique-constant space squares
to $dI$ and has trace $-m$, so $d$ must also be an integer square.
These constraints generalize the two-block argument for a
defect matching. They do not force the defect graph to be a
union of cliques. In particular the 6-regular order-36 witness
has a connected, 5-regular defect graph, not a clique.

Run **python3 verify_design_completion.py** to check the loop
criterion on three known polarity graphs and the two
counterexamples to the extra hypotheses. Neither completion
proves a positive deficit on any infinite family.
