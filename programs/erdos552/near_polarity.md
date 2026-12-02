# Defect integrality below the polarity order

Let $N=d^2+d+1-t=d^2+j$ with $j>0$. For a **regular** $C_4$-free
graph of degree $d$, the [defect graph](spectral.md) is connected
and its Laplacian $L_D$ restricts to $jI+A^2$ on $\mathbf 1^\perp$.
Let $p(x)=\chi_A(x)/(x-d)$ and $q(y)=\chi_{L_D}(y)/y$. Both have
integer coefficients, and taking products over the $N-1$ nonprincipal
adjacency eigenvalues gives

$$
 q(j+x^2)=(-1)^{N-1}p(x)p(-x).
$$

In particular, if $a$ is a positive nonsquare integer, the
multiplicity of the defect Laplacian eigenvalue $j+a$ must be even:
its adjacency preimages $+\sqrt a$ and $-\sqrt a$ have equal
multiplicities by rational conjugacy.

If $\tau(D)$ is the number of defect spanning trees, the matrix-tree
theorem and the polynomial identity give

$$
 N\tau(D)=(-1)^{N-1}q(0)
       \equiv (-1)^{N-1}q(j)=p(0)^2\pmod j.
$$

Since $N\equiv d^2\pmod j$, when $\gcd(d,t-1)=1$ the tree count
itself is a square residue modulo $j$ (meaning a residue of some
integer square, possibly zero). In particular this applies at
$t=2$, where $j=d-1$. These constraints test a proposed regular
defect graph; they do not force regularity or give an order
exclusion without a further restriction on the defect spectrum.

## An infinite family at $t=3$

For every prime $q\equiv3\bmod4$, the orthogonality graph on the
projective plane over $\mathbb F_q$ using the standard dot product
is $C_4$-free: the common neighbors of two distinct points lie in
the intersection of their two distinct polar lines, consisting
of just one point. Its nonabsolute points have degree $q+1$ and its
absolute points (those orthogonal to themselves) have degree $q$.

Delete the three projective coordinate axes $e_1,e_2,e_3$. They are
nonabsolute, and none is adjacent to an absolute point: the other
two coordinates of such a point would give a nontrivial solution
of $x^2+y^2=0$, impossible for these primes. The unique projective
point orthogonal to two different axes is the third axis. Thus
every surviving nonabsolute point loses at most one neighbor and
every absolute point keeps its degree. The resulting graph has
$q^2+q-2$ vertices and minimum degree at least $q$. Any saturated
extension on the same vertex set still has minimum degree exactly
$q$: minimum degree $q+1$ would require
$N\ge(q+1)q+1$ by counting distinct two-step neighbors of one vertex.
Consequently $t=3$ cannot give a deficit at these infinitely many
orders. The undeleted graph and either one-axis deletion also give
minimum-degree-$q$ examples at $t=0$ and $t=1$ for the same primes.

## Every offset $1\le t\le q$ in characteristic two

Let $q$ be a power of two and use the same dot product over $\mathbb F_q$.
The absolute points form the line $\ell:x+y+z=0$, since
$x^2+y^2+z^2=(x+y+z)^2$. Its pole $p=[1:1:1]$ lies off that line.
The absolute points are pairwise nonadjacent: the polar line of an
absolute point $a$ meets $\ell$ only in $a$. Every point outside
$\ell\cup\{p\}$ is adjacent to exactly one absolute point, since
its polar line meets $\ell$ in exactly one point.

Fix $a\in\ell$ and delete $a$ and any $t-1$ of its $q-1$ neighbors
other than $p$. No surviving absolute point loses a neighbor.
Two deleted neighbors of $a$ have only $a$ as a common neighbor.
Also $a$ and any of its neighbors have no common neighbor: their
polar lines intersect at $a$ itself, not a neighbor of $a$. Therefore
no surviving nonabsolute point loses more than one neighbor. This
gives a $C_4$-free graph on $q^2+q+1-t$ vertices of minimum degree
$q$, and the same two-step bound as above shows that any saturated
extension has minimum degree exactly $q$.

For $t=q$, the resulting graph on $q^2+1$ vertices is $q$-regular.
The pole loses $a$. Every surviving nonabsolute point other than the
pole is nonadjacent to $a$ and has a unique common neighbor with
$a$ by intersection of the two polar lines. That common neighbor
is not $p$, which is adjacent only to absolute points. It is one
of the deleted neighbors of $a$, so every surviving nonabsolute
point loses exactly one neighbor.

Thus the square-plus-one order in H has deficit zero for every
power of two, and no fixed positive offset $t$ from polarity order
can give a deficit for all large even $d$. These constructions
do not address even $d$ that are not powers of two.

Run **python3 verify_offsets.py** from this directory. It checks the
shifted determinant and residue on the regular order-17–20 certificates
and tests both deletion constructions.
