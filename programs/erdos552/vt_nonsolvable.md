# Reducing the vertex-transitive problem to quasiprimitive actions

Put $N=q^2+q+2$, $q=740+1764j$. Among the
$\gg X/\log X$ squarefree almost-prime parameters
$q\le X$ from [Lemke Oliver's Theorem 1 and its proof](cayley_forcing.md),
all but $o(X/\log X)$ have the following property:
**a vertex-transitive simple $C_4$-free graph of
degree at least $q-1$ on $N$ vertices cannot
admit a nonquasiprimitive transitive group.**
Here quasiprimitive means every nonidentity
normal subgroup is transitive, not that the
group preserves no block system. The case
$N=2p$ is excluded for all transitive groups;
the quasiprimitive case at $N=2rp$ is not settled.

As in [the prime-block argument](vt_prime_blocks.md),
the degree threshold forces connectedness.
Use the [large-prime packing test](symmetric_forcing.md)
to dispose of $N=2p$ and of $N=2rp$ with $r<p$
and $(2r+3)^2\le q+10$. Indeed in these cases
$p>q+3$ and $p$ acts semiregularly by Cauchy's
theorem and the fixed-point argument there,
even when the transitive group is nonsolvable.
In the remaining semiprime cases $r\gg\sqrt q$.

## Two equal blocks or a normal involution

By McKay–Praeger, [*Vertex-transitive graphs
which are not Cayley graphs, II*, Theorem 1](https://users.cecs.anu.edu.au/~bdm/papers/cheryl2.pdf),
every vertex-transitive graph of order $rp$ is
Cayley unless one of the following holds:
\[
 r^2\mid p-1,\quad p=2r-1,\quad p=(r^2+1)/2,\quad
 p=2^a\pm1,\quad (r,p)=(7,11).
\]
We list a superset, omitting the extra conditions on
$r$ in the power-of-two cases. This classification
uses CFSG through the primitive cases. Away from
$r\mid p-1$ any group of order $rp$ is cyclic.

If a transitive group preserves two blocks, the
setwise stabilizer of either is transitive there.
The induced graphs are Cayley on cyclic groups of
order $rp$ outside the preceding exceptions, even
if their regular groups do not extend to the whole
graph. Their internal degree is at most two:
two distinct inverse pairs in an abelian Cayley
connection set make a four-cycle. Thus the
cross-degree $d$ is at least $q-3$.
Counting two-edge paths within one half via the
other gives $d(d-1)\le rp-1$, false for $q\ge740$.

If there is a normal involution, it is central and
semiregular. The simple quotient on pairs has at
most one matching between any two distinct pairs,
since two would give a $K_{2,2}$. Internal edges
are uniform by transitivity. They must all be
absent: otherwise a cross matching and the two
internal edges give a four-cycle. This is a
connected two-sheeted cover of its quotient.
We do not assume that a regular group of the
quotient lifts. Instead, the quotient has degree
$k\ge q-1$ and is Cayley on a cyclic group of odd
order $rp$, so its connection set is inverse-closed.
For any four-cycle of the quotient to lift without
a four-cycle, the sum of the four matching shifts
must be one in $\mathbb Z_2$. Pick two generators
$a\ne\pm b$. For every $x$ in the cyclic group,
$(x,x+a,x+a+b,x+b)$ has four distinct vertices.
Sum the parity equations over all $x$. Every
edge term cancels with its translated copy
(the first and third edges are translates,
as are the second and fourth). Yet the right
side is $rp\equiv 1\pmod 2$, a contradiction.
In particular an odd-order abelian Cayley graph
of degree at least three has no $C_4$-free
two-sheeted cover.

## Minimal normal subgroups with prime or twice-prime orbits

Let $G$ be a transitive automorphism group and $M$
an intransitive minimal normal subgroup. Then $M$
is an elementary abelian group or a product of
isomorphic nonabelian simple groups. Its orbit size
divides $2rp$. The remaining proper orbit sizes
besides $rp$ are $2,r,p,2r,2p$.
If its orbits have size two, $M$ embeds in a
product of groups of order two and so is abelian.
The normal abelian subgroup lemma makes $M$
semiregular, so it has order two and the cover
argument applies.

If the orbit size $u$ is an odd prime, the action
on each orbit is faithful by the kernel argument
in [the prime-block note](vt_prime_blocks.md),
and Burnside's prime-degree theorem gives affine
or doubly transitive actions. The affine case gives
a normal cyclic subgroup of order $u$, so the
odd-prime lifting result there applies if
$r\nmid p-1$.

In the doubly transitive case there are no internal
edges. A pair of adjacent orbits is joined by a
matching or a regular bipartite graph of degree
$d\ge2$ satisfying $u=d(d-1)+1$: every pair in
the first orbit must have exactly one common
neighbor in the second. There is at most one
such thick adjacency per orbit. There must be
at least one somewhere. Otherwise all nonempty
adjacencies are equivariant matchings, so connectedness
of the quotient identifies all orbit actions using
matchings along a spanning tree. Every other
matching is then the identity in those coordinates,
since the centralizer of a doubly transitive
action of degree $>2$ is trivial. That would
disconnect the graph. If $u=p>4q$, the degree
bound in the prime-block note already excludes
degree $q-1$. Thus we need only discard parameters
where an odd prime factor $u\ll q$, $u\gg\sqrt q$
is of the form $d(d-1)+1$.

Now let the orbit size of $M$ be $2s$ with
$\{s,t\}=\{r,p\}$. Its action on any orbit is
simple. To see this, the image of $M$ on an
orbit is a product of simple factors; it is
nonabelian since abelian normal subgroups are
semiregular and a minimal abelian normal subgroup
has prime-power order. A simple factor has orbits
of equal length, which must divide $2s$ and cannot
be two. If its orbit size were $s$, every other
simple factor, commuting with it, would fix each
of the two orbits setwise, inconsistent with
transitivity. Thus a factor is transitive; its
centralizer there is semiregular of order dividing
$2s$ and cannot contain another simple factor.
The action is also faithful: the kernel on an
orbit is normal in $M$ and its image on an
adjacent orbit is either trivial or transitive
by simplicity. The latter gives a $K_{2s,2s}$.
Propagate equal kernels along edges and use
connectedness. In particular $M$ is simple.

Take $P\in\operatorname{Syl}_s(M)$. The Frattini
argument $G=M N_G(P)$ makes $N_G(P)$ transitive
on the $t$ orbits of $M$. In each orbit $P$ acts
faithfully with two orbits of size $s$: $s^2>2s$
and the point stabilizer contains no Sylow
$s$-subgroup. Thus $P\cong C_s$ or $C_s^2$.
Its normalizer in the symmetric group on a
block permutes the two
$P$-orbits and normalizes the cyclic actions
on them. Its order divides $2s^2(s-1)^2$.

Let $J$ be the kernel of the action of $N_G(P)$
on the $t$ blocks. The kernel of its restriction
to any one block centralizes $M$: commutators
with $M$ lie in $M$ and fix that block pointwise,
and the action of $M$ there is faithful. This
restriction kernel fixes all blocks setwise; on
each it embeds into the product of the
centralizers of the transitive $M$-actions.
Those centralizers have orders dividing $2s$.
Consequently $t\nmid |J|$ if $t\nmid s-1$.
An element of order $t$ in $N_G(P)$ then induces
a regular cyclic action on the blocks. It
centralizes $P$ when $t\nmid s^2-1$, by the
orders of $\operatorname{Aut}(C_s)$ and
$\operatorname{GL}(2,s)$. Choose an order-$s$
element of $P$ moving all points of one block
(avoid both proper orbit kernels). It moves all
points on every block by commutation with the
order-$t$ element. The two elements generate
a cyclic semiregular group of order $rp$ with
two orbits, and the packing bound excludes the
target degree.

## Exceptional parameter counts

* The remaining cases $r\mid p\pm1$ are
  $o(X/\log X)$. Use the argument of
  [the Cayley proof](cayley_forcing.md) for either
  sign: $p=tr\pm1$ gives
  $q^2+q+2\equiv\pm 2r\pmod{r^2}$ with at most
  two roots and $q<9r^2$. For $r>\eta X$ use
  $(4tr\pm2)^2-2t(2q+1)^2=14t+4$, with $t$
  bounded. Also $p\mid r\pm1$ is impossible for
  distinct odd primes $r<p$.
* For $p=2r-1$ one has
  $(4r-1)^2-(2q+1)^2=8$, so only finitely many
  parameters. For $p=(r^2+1)/2$, $N=r^3+r$,
  giving $O(X^{2/3})$ possible $r$ and at most
  one parameter per $r$. For $p=2^a\pm1$, there
  are $O(\log X)$ possible $p$ of size at most
  $O(X^2)$; on each dyadic interval $Y<q\le2Y$,
  $p\gg Y$ and $q^2+q+2\equiv0\pmod p$ has
  at most two roots, giving $O(\log^2 X)$ in total.
  The fixed pair contributes at most one parameter.
* On $Y<q\le 2Y$, an exceptional $u=d(d-1)+1$
  with $u\gg\sqrt Y$ and $u\ll Y$ contributes
  $O(Y/u+1)$ possible $q$ by the same root count.
  Summing over $d\gg Y^{1/4}$ up to $O(\sqrt Y)$
  gives $O(Y^{3/4})$. Summing dyadically gives
  $O(X^{3/4})$.

## What remains in the classifications

[Gamble–Praeger](https://doi.org/10.1515/jgth.2000.020)
classify the non-Cayley orders $2rp$ using CFSG.
By the criterion in their abstract, outside
$r\mid p-1$, $p=4r-1$, and the fixed pairs
$(7,11)$ and $(7,19)$, the only non-Cayley
orders have an odd prime factor $1\bmod 4$.
The case $p=4r-1$ contributes $O(\log X)$,
since $(8r-1)^2-2(2q+1)^2=15$ is a fixed norm
equation. Thus the classification also gives
full vertex-transitive exclusions at the terms
with both odd primes $3\bmod 4$, apart from
$o(X/\log X)$ exceptions already counted.
Lemke Oliver's theorem does not supply a count
of almost primes with both factors in those
classes; even forcing $N/2\equiv1\bmod4$ would
allow both factors to be $1\bmod4$.

For the remaining orders the full automorphism
group would be quasiprimitive (as would every
transitive subgroup of it). The squarefree
specialization of the O'Nan–Scott–Praeger
classification gives almost simple type
(Bamberg–Praeger, [*Finite permutation groups
with a transitive minimal normal subgroup*,
Theorem 4.1](https://doi.org/10.1112/S0024611503014631);
see the squarefree application in Dobson–Spiga,
[*Cayley numbers with arbitrarily many distinct
prime factors*, proof of Theorem 1.2](https://arxiv.org/abs/1509.05221)).
An almost simple quasiprimitive group can still
be imprimitive: in that case the socle is
transitive and a block system can have trivial
kernel. The intransitive-normal-subgroup
argument does not handle such a system.
Nor does Li–Seress's squarefree primitive
classification enumerate those imprimitive
actions. No estimate for the remaining
quasiprimitive cases is asserted here.
