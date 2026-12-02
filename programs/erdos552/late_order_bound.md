# First late order: a next-degree exclusion

For every integer $d\ge2$,
$\mu(d^2+d+2)\le d$. This is the graph formulation of
Parsons's sharpened Ramsey upper bound at star size $d^2+1$,
as restated in [Zhang–Broersma–Chen, Theorem 1.1](https://doi.org/10.5614/ejgta.2014.2.2.3).
Here is a defect-spectrum proof using one small published value.

Put $k=d+1$, so the order is $N=k(k-1)+2$. If the minimum degree
is at least $k$, the [local defect identity](structure.md) has
slack one: any excess degree makes it negative since $k-1\ge2$.
Thus the graph is $k$-regular and its defect graph $D$ is a perfect
matching. Use $A$ and $D$ for the adjacency matrices. The two-path
identity $A^2=(k-1)I+J-D$ shows that $A$ commutes with $D$.

Split the vertex space into vectors constant on each defect pair
and vectors antisymmetric on each pair. Write $B,S$ for the two
blocks of $A$, using the pair sums and differences as bases.
Then

$$
 B^2=(k-2)I+2J,\qquad S^2=kI .
$$

Both blocks are real symmetric since each basis is orthogonal with a
common norm. An edge is a defect edge exactly when it belongs to
no triangle. At each vertex the incident triangle edges occur in
pairs. The unique defect neighbor is consequently adjacent in
the original graph exactly when $k$ is odd. If $k$ is odd,
$\operatorname{tr}B=N/2$ and $\operatorname{tr}S=-N/2$; if $k$
is even both traces are zero.

The eigenvalue of $B$ on constants is $k$; off constants its
eigenvalues are $\pm\sqrt{k-2}$. If $k$ is odd, its nonprincipal
trace $N/2-k=(k-1)(k-2)/2$ is nonzero, so $k-2$ is a square.
The nonzero trace of $S$ likewise forces $k$ to be a square.
Two integer squares cannot differ by two. If $k$ is even, the
nonprincipal trace of $B$ is $-k$, so $k-2=a^2$ with the positive
integer $a$ dividing $k$ and therefore dividing two. Only $k=6$
is possible. At $k=6$ the order is 32, and the
[known value](https://arxiv.org/html/2409.12770#S3)
$R(C_4,K_{1,26})=32$ excludes minimum degree six.

At the second late order $N=d^2+d+3$ for even $d\ge4$, a proposed
minimum degree $k=d+1$ gives slack two and hence regularity by the
same local identity. Both $k$ and $N$ are odd, which violates
handshaking. So $\mu(N)\le d$ there as well. At the third late order
$N=d^2+d+4$, [Boza, Theorem 4](https://arxiv.org/html/2409.12770#Thmtheorem4)
gives $\mu(N)\le d$ if $d\equiv2\bmod6$ and $d\ge8$, by translating
the bound at star size $d^2+3$.

These are upper bounds on the *next* degree, not positive-deficit
bounds. In particular the [exact order-32 certificate](late_windows.md)
has $\mu(32)=5$, so $d+1=6$ not being a prime power does not force a
positive deficit even at the first late order.

## The two deficit thresholds at the first late order

Write $N=q^2+q+2$, with $q\ge2$, so $\lfloor\sqrt N\rfloor=q$.
The exact complement-star translation is

| Graph-order bound | Equivalent Ramsey bound |
|---|---|
| $\mu(N)\le q$ | $R(C_4,K_{1,q^2+1})\le N$ |
| $\mu(N)\le q-1$ (deficit one) | $R(C_4,K_{1,q^2+2})\le N$ |
| $\mu(N)\le q-2$ (deficit two) | $R(C_4,K_{1,q^2+3})\le N$ |

For prime powers, Parsons gives equality in the first row, not
either of the others. By monotonicity the other two bounds would
also be equalities if true. At $q=13$ this gives $\mu(184)\le13$;
the [checked witness](above_polarity.md) gives $\mu(184)\ge12$.
Thus $R(C_4,K_{1,172})>184$. The exact value
$R(C_4,K_{1,170})=184$ does not decide whether
$R(C_4,K_{1,171})$ equals 184.

Neither the deficit-one nor the deficit-two exclusion can hold
universally at this order. For every power of two $r\ge4$, set
$q=r-1$. Join distinct nonzero vectors $u,v\in\mathbb F_r^2$
when $\det(u,v)=1$. The relation is symmetric in characteristic
two and the graph is $r$-regular: for each nonzero $u$ this
equation has $r$ solutions and none is zero or $u$. Two
nonproportional vectors impose independent linear conditions
on a common neighbor; proportional distinct vectors have no
common neighbor. Thus the graph is $C_4$-free. Delete any
subset of the $r-1$ nonzero vectors on one radial line; each
survivor loses at most one neighbor. This gives minimum degree
at least $q$ at **every** order
$q^2+q\le N'\le(q+1)^2-1$, including $N$. Combining with the
upper bound above gives $\mu(q^2+q+2)=q$ for these infinitely
many $q$, without requiring $q$ itself to be a prime power.
This is the characteristic-two radial-line construction from
the [construction screen](extended_construction_screen.md),
not a construction filling the prime-power gaps.

The defect matching above depends on the slack being exactly
one at minimum degree $q+1$. At minimum degree $k=q$ or $q-1$,
the maximum defect degrees allowed by the two-path identity
are $2q+1$ or $4q-1$, respectively. At $q=13$ these are 27 and
51. The [projected second moment](early_square_defect.md)
still applies with these slacks, but it does not force either
defect graph to be a matching. If the graph is $q$-regular,
the defect Laplacian on constants' complement is $A^2+(q+2)I$.
For odd $q$, the [tree-count congruence](near_polarity.md)
therefore makes the defect tree count a square residue modulo
$q+2$ (15 at $q=13$). This tests an individual regular defect
graph; it does not force regularity or exclude arbitrary graphs.

Run **python3 verify_early_square_defect.py** to check the
$q=7$ deletion band including its first late order.

## How much deficit is needed?

Put $D_N=\lfloor\sqrt N\rfloor-\mu(N)$ and choose star size
$s=N-\mu(N)-1$. The complement-star reduction gives $r(s)\le N$.
For $d=\lfloor\sqrt N\rfloor\ge3$, the two-step count gives
$\mu(N)\le d+1$, so $s\ge(d-1)^2$ and

$$
 s+\sqrt s-r(s)\ \ge\ \sqrt s-\mu(N)-1\ \ge\ D_N-2.
$$

Conversely, if $R(C_4,K_{1,s})=N\le s+\sqrt s-c$, then
$\mu(N)\le N-s-1$ and $D_N\ge\sqrt N-(N-s)\ge c$.
Thus unbounded positive deficits along graph orders are equivalent
to the unbounded Ramsey savings needed in Erdős 552(ii). The
next-degree exclusions above do not establish even deficit one
at infinitely many graph orders.
