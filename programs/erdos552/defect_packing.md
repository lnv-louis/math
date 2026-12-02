# Packing constraints on defects and sparse sets

Let $G$ be a simple $C_4$-free graph on $N$ vertices
of minimum degree at least $d$. Its defect graph $D$
joins pairs with no common neighbor in $G$.

## The integer subset bound

Let $U$ have size $L$, where $0<L<N$, and internal
degree sum $j=2e_G(U)$. Put
$B(m,z)=m\binom{a}{2}+ab$ for $z=ma+b$, $0\le b<m$.
Then
\[
 B(L,j)+B(N-L,\max(0,dL-j))
 \le \binom L2-e_D(U).                                      \tag{1}
\]
Indeed, summing $\binom{|N_G(v)\cap U|}{2}$ over all
$v$ counts each covered pair of $U$ exactly once.
The total of $|N_G(v)\cap U|$ over $v\in U$ is $j$,
and over $v\notin U$ it is at least $dL-j$. In a class
of $m$ vertices receiving $z$ incidences the sum of
binomial coefficients is minimized by balanced
entries: transferring one unit from a larger entry to
one at least two smaller decreases the sum. The
minimum is nondecreasing in $z$.

This refines the [sparse-set bound](symmetric_forcing.md)
without assuming regularity or symmetry. For a large
set one can keep the contributions of both parts in
Cauchy–Schwarz. Write $c=L/N$, let $k$ be the mean
full degree in $U$, and put $c_v=|N_G(v)\cap U|$.
The same count gives the exact identity
\[
 \sum_v(c_v-ck)^2=L[L-1+k-ck^2]-2e_D(U).
\]
The average deviations on $U$ and its complement are
$j/L-ck$ and $-L(j/L-ck)/(N-L)$, respectively.
Applying Cauchy–Schwarz separately to both yields
$(j/L-ck)^2\le(1-c)[L-1+k-ck^2]$.
For $N=q^2+q+1+s$ and $d=q-1$, the full degree is
$q+O_s(1)$, so uniformly in $U$ the right side is
$O_s(q)$ and $j/L=cq+O_s(\sqrt q)$.
In particular every positive-fraction set has average
internal degree of order $q$. Greedy deletion of a
vertex and its neighbors gives an independent set of
order at least $N/(\Delta+1)$, only order $q$ with the
available bound on $\Delta$; it does not force a set
violating (1).

At the finite orders, enumerate even $j\le hL$ in (1)
with $e_D(U)$ replaced by zero. The resulting upper
bounds on $L$ are:

| $N$ | $q,s$ | $d$ | Average degree $\le0$ | $\le1$ | $\le2$ |
|---:|:---:|---:|---:|---:|---:|
|185|13,2|12|62|77|91|
|185|13,2|13|48|62|75|
|422|20,1|19|110|133|156|
|423|20,2|19|111|134|157|
|422|20,1|20|89|110|130|
|423|20,2|20|90|110|131|

These exclude specific sparse subsets, not any of the
listed minimum degrees. Known degree-excess packings
at these orders use more information than the size of
a high-degree class and its induced average degree.

## Defect cliques and potential additions

If $U$ is a clique in $D$, its $G$-neighborhoods are
pairwise disjoint, so $|U|\le\lfloor N/d\rfloor$.
More generally, if at most an $\epsilon$ fraction of
its pairs have a common neighbor, select $d$ incidences
at each point of $U$ in the partial incidence matrix.
Counting the selected incidences by lines and applying
Cauchy–Schwarz gives $d^2 L/N-d\le\epsilon(L-1)$.
Hence for $N=q^2+q+O(1)$, $d=q-1$ and $\epsilon=o(1)$,
even an almost-clique in $D$ has size at most
$(1+o(1))q$.

For a fixed point $x$, a missing incidence to a line
$y$ can be added by itself exactly when the whole old
line $N_G(y)$ lies in $D(x)$. More generally if $m$
distinct lines each have at least $k$ members in $D(x)$,
then $mk-\binom m2\le|D(x)|$: choose $k$ such members
per line and use the pairwise intersection bound one.
For $s=1,2$, $d=q-1$ and $q>13+s$, each point has at
most four individually legal additions, since five
such lines require at least $5(q-1)-10>4q+s-2$ defect
partners. The same holds for lines by duality. Even at
the finite orders, the cap per point or line is five at
$(185,12)$, two at $(185,13)$, four at $(422,19)$ and
$(423,19)$, and two at $(422,20)$ and $(423,20)$.
This bounds choices for addition-only completion,
without guaranteeing that any choices exist or can
be made simultaneously.

## A necessary defect decomposition for nearby-plane stability

Suppose the original labeled graph incidence matrix is
within $o(q^2)$ entry changes of the incidence matrix of
a projective plane of order $q+t$, after independent
selection of $N$ old point and line labels, for fixed
$t\ge1$. On the old points the plane restriction has
defect graph exactly the union of the cliques on the
old points of each omitted line. The cliques have
disjoint edge sets by uniqueness of the line through
a pair. An incidence edit can change only pairs seen
in its row, at most $O(q)$ of them per edited entry:
both compared row sizes are $O(q)$, so this also
holds when multiple entries change in the same row.
Thus $D$ must differ in only $o(q^3)$ pairs from that
union. Dually the same holds for the original line
defects, with the omitted points in place of omitted lines.

There are $H=2tq+O(1)$ omitted labels in each part.
The number $M$ of incidences between omitted points and
omitted lines satisfies $M^2/H-M\le H(H-1)$ by
pair packing, hence is $O(q^{3/2})$. Therefore all but
$o(q)$ of the omitted lines have $(1+o(1))q$ old
points: for instance only $O(q^{3/4})$ lose more than
$q^{3/4}$ points. The $o(q^3)$ pair errors and
edge-disjointness then imply that all but $o(q)$
of those cliques are $(1-o(1))$-dense in $D$,
and $e(D)=(t+o(1))q^3$. This is more than a
near-total pair-coverage requirement: it calls for
about $2tq$ almost-cliques of almost maximal size,
simultaneously on both sides.

The partial-incidence estimate in
[polarity_stability.md](polarity_stability.md) gives
maximum defect degree $O(q)$, not this decomposition
or the incidence labeling. In its radial family,
$\Omega(q^3)$ defect pairs already lie in a single
partition into $q+1$ cliques; deleting $o(q^2)$ labels
cannot erase them, since each removed label costs
only $O(q)$ defect pairs. Thus a claim that almost
all defect pairs can be removed by trimming $o(q^2)$
labels cannot hold in general. This is compatible
with the actual nearby plane in that example. The
subset inequalities are necessary constraints and
do not establish the decomposition for a general
candidate, or a projective-plane completion from it.
