# Deficit two beyond the polarity order

Write $N=q^2+q+1+s$, where $s>0$ is fixed. The order
$q^2+q+3$ is $s=2$. For $1le sle q-1$ the integer
square root of $N$ is $q$, so deficit two means
$\mu(N)\le q-2$.

## Two ways to avoid a deficit

If $r=q+1$ is a prime power, take the orthogonal polarity
graph of order $r^2+r+1$ and remove the closed neighborhood
of an absolute point. Such a point is in no triangle, so
each survivor loses at most one neighbor; the order drops
to $r^2$. Distinct absolute points are nonadjacent: their
span would otherwise be a two-dimensional totally isotropic
subspace of a nondegenerate three-dimensional space. Thus
any other absolute point survives and originally
had exactly one common neighbor with the first point, so
its surviving closed neighborhood has $r$ points. Delete
any subset of that second closed neighborhood containing
its center, or delete nothing. Again each
survivor loses at most one neighbor, by the absence of
triangles at the center and uniqueness of common neighbors.
This gives minimum degree at least $r-2=q-1$ at every
order from $q^2+q$ to $(q+1)^2$.

**The converse fails infinitely often**, even with $q+1$
composite and not a prime power. Take $r=2^{2a}$, $a\ge2$,
and $q=r-2$. Then $q+1=(2^a-1)(2^a+1)$ is the product
of coprime integers both larger than one. The nonzero vectors
of $\mathbb F_r^2$, adjacent when their determinant is one,
form the [characteristic-two radial host](late_order_bound.md).
It is $r$-regular and $C_4$-free. Delete any subset of the
nonzero points on three distinct lines through the origin.
Each survivor loses at most three neighbors. Thus

$$
\mu(N)\ge r-3=q-1
\quad\text{for every }q^2+q\le N\le r^2-1.
$$

In particular no order in the late band of these infinitely
many $q$ has deficit two. Here $q$ itself need not be a prime
power. The first example, $q=14$, gives minimum degree 13
at order 213. Already at prime $q=5$, the
[checked certificate and cited Ramsey bound](late_windows.md)
give $\mu(33)=5$. At $q=6$, where $q+1=7$ *is* a prime
power, the [known value](degree_six.md) gives $\mu(45)=6$.

## A polarity-core obstruction allowing rewiring

Suppose an $N$-vertex $C_4$-free graph $G$ of minimum degree
at least $q-1$ has a labeling by the surviving points of a
polarity plane of order $q$ after deleting $t$ points, plus
$b=t+s$ new vertices. Use the original symmetric polarity
relation on points, **with loops** on the absolute points.
Suppose each surviving point is incident to at most $r$
edges of $G$ that join old points not incident in the
polarity relation. There is no separate restriction on how
many old edges may be deleted.

Set $m=q-b\ge2$, $D=2+b+r$, and let $U$ be the union of
the $t$ polar lines of the deleted points. Each new vertex
has a neighborhood $S$ among old points of size $h\ge m$.
Let $a_x$ count the new neighbors of an old point $x$.
In the looped polarity relation each point has $q+1$
neighbors; at least $q-1-r-a_x$ of them are still adjacent
to $x$ in the old part of $G$. Thus the number of missing
old incidences at $x$, including loops and incidences with
deleted points, is at most $2+r+a_x\le D$.

For a surviving point $p$, put
$\ell_p=|S\cap N_{\rm pol}(p)|$. At most one of these
incidences can survive in $G$: two would give a four-cycle
through $p$ and the new vertex. Thus $\ell_p\le D+1$ and
$(\ell_p-1)_+$ is bounded by the number of missing incidences
at $p$ from $S$. By symmetry, summing those missing incidences
over surviving $p$ counts at most
$\sum_{x\in S}(2+r+a_x)\le (3+r)h+b-1$.
The last inequality holds because another new vertex has at
most one common old neighbor with the first new vertex.

Each pair of distinct points meets at a unique common
neighbor in the looped relation. If one point of the pair
is outside $U$, that neighbor survives. There are at least
$k(h-1)/2$ such pairs, where $k=|S\setminus U|$. Consequently

$$
\frac{k(h-1)}2
\le \sum_{p\text{ surviving}}\binom{\ell_p}{2}
\le \frac{D+1}{2}\big((3+r)h+b-1\big).
$$

The resulting bound on $k$ decreases with $h$, so we may
replace $h$ by $m$ and set

$$
K=\left\lfloor\frac{(D+1)((3+r)m+b-1)}{m-1}\right\rfloor .
$$

The $b$ old neighborhoods of the new vertices meet pairwise
in at most one point. Their total size inside $U$ is therefore
at most $|U|+\binom b2$: a point counted $j$ times contributes
$j-1\le\binom j2$ to the overcount. Necessarily

$$
b(m-K)\le t(q+1)+\binom b2. \tag{1}
$$

For fixed $t$ and $s>0$, (1) rules out any labeling of the
specified type with $r=o(\sqrt q)$ as $q\to\infty$: then
$K=o(q)$, while the leading coefficients of the two sides
are $b$ and $t<b$. For instance, at $s=2$, $t=0$, and
$r=0$, the inequality fails for every $q\ge19$. This
excludes attaching two vertices to a full polarity core
even if arbitrary old edges may be discarded. The argument
is conditional on a core labeling; it does not assume such
a labeling exists in every graph of minimum degree $q-1$.

## The missing step

At minimum degree $q-1$, the two-path slack
$N-1-(q-1)(q-2)=4q+s-2$ bounds the maximum degree of the
defect graph, not the number of non-polarity incidences
in some labeling. Even in the regular case, the defect
Laplacian relation on constants' complement is only
$L_D=A^2+(3q+s)I$. Neither statement produces the plane or
the incidence-by-incidence proximity used in (1).
A structural result at the scale used above would need to
force a polarity labeling after omitting boundedly many
points, with $o(\sqrt q)$ new incidences at *every* surviving
point, or replace this strong labeling assumption by a
weaker hypothesis. This is the gap in the conditional argument.

For a concrete infinite set of prime-power parameters not
settled by the [construction screen](extended_construction_screen.md),
take $q=3^{1+420k}$ with $k\ge1$. The exact prime valuations
at $q+1,\ldots,q+5$ are respectively $v_2=2$, $v_5=1$,
$v_3=1$, $v_7=1$, and $v_2=3$. These follow from
$q\equiv3$ modulo $16,25,49$, and from $q/3\equiv0\pmod3$.
Each integer is larger than the indicated prime power,
so none is a prime power. The order-$q$ polarity
families in the screen end at $q^2+q+1$ and the screen
uses no parameters beyond $q+5$ in this block. Surviving
the screen is not a proof of deficit two.

Run **python3 -B verify_late_deficit.py** for independent
finite-field witnesses and checks of the conditional bound
on the stored order-33 graph.
