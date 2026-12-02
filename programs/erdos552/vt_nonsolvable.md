# Deficit two for vertex-transitive graphs at almost-prime orders

**Theorem (using CFSG and the classification in Yu–Zhou,
arXiv:2610.35976v1).** There are infinitely many deficit-2
orders among all vertex-transitive $C_4$-free graphs.
Specifically, put $N=q^2+q+2$, $q=740+1764j$. Among the
$\gg X/\log X$ squarefree almost-prime parameters
$q\le X$ from [Lemke Oliver's Theorem 1 and its proof](cayley_forcing.md),
all but $o(X/\log X)$ are such that every vertex-transitive
simple $C_4$-free graph of order $N$ has degree at most
$q-2=\lfloor\sqrt N\rfloor-2$. The new input for
imprimitive quasiprimitive groups is a preprint, not a
published classification. Quasiprimitive means every
nonidentity normal subgroup is transitive.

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

## Primitive actions

Write $k$ for the degree of a hypothetical graph. Then
$q-1\le k\le q+1$ by $k(k-1)\le N-1$.
A doubly transitive group forces a complete graph. If a
transitive group has rank three (two nontrivial suborbits),
a nonempty noncomplete invariant graph is strongly
regular: one non-diagonal orbital is adjacency and the
other is nonadjacency. The common-neighbor counts
$\lambda,\mu$ on these two relations are at most one.
Connectedness and noncompleteness give a distance-two
pair, so $\mu=1$. Counting edges from a fixed vertex's
neighbors to its nonneighbors yields
$k(k-1-\lambda)=N-1-k$, i.e. $N=k^2-k\lambda+1$.
For $\lambda=1$ this is odd. For $\lambda=0$ it
would give a square $N-1$ strictly between $q^2$
and $(q+1)^2$.

[Du–Tian–Yu, *Hamilton cycles in primitive graphs of
order $2rs$*](https://doi.org/10.26493/1855-3974.2930.8e4),
§3, Tables 1–2 (the primitive lists from Gamble–Praeger),
exhaust the primitive cases of rank at least three. This
is a CFSG-dependent input. The infinite families in
Table 1 and the alternating family in Table 2 all have
triangular degree $N=a(a+1)/2$ (replace $a$ by $a-1$
for the minus sign). Table 2, row 6 prints $c(c+1)/2$
for $A_c$ on 2-sets; the action has degree $c(c-1)/2$,
also triangular. Then
[
 (2a+1)^2-2(2q+1)^2=15.
]
This gives $O(\log X)$ exceptional parameters, by the
fixed-norm argument used above. The two Grassmann actions
in Table 2 have rank three already for the socle (see
Lemma 3.12, Cases 1–2); their two nontrivial suborbits
are distinguished by intersection dimension. The two
orthogonal actions also have rank three for the socle
(Lemmas 3.13–3.14). The other rows have fixed degrees.

## Imprimitive quasiprimitive actions

[Yu–Zhou, *On Hamilton cycles in quasiprimitive graphs
of order $2pq$*, Theorem 1.1 and Table 1](https://arxiv.org/abs/2610.35976v1)
classify these actions for $p>r>5$ (their $q$ is our $r$).
This is a CFSG-dependent preprint input; we use the action
list, not their Hamiltonicity theorem. The preliminary
small-quotient test handles $r\le5$.

* Rows 1–2 and 7–8 have $p=2r\pm1$, already excluded
  by the $r\mid p\pm1$ count. Row 3 has field size
  $2p-1$ with $r\mid 2p-2$, also counted there.
* Row 6 has $p=(r^2+1)/2$, already counted. Rows 9–10
  have fixed degree $506$.
* In row 4 the socle is $\mathrm{PSL}(d,u)$ and the
  blocks have size two, with the projective point or
  hyperplane action on $rp$ blocks. That action is
  doubly transitive. Connectedness gives an edge between
  two blocks, hence between every two distinct blocks.
  Counting cross edges gives $k\ge(rp-1)/2>q+1$.
* In row 5 the blocks have size $2r$ and the socle is
  $\mathrm{PSL}(d,u)$, with projective degree
  $p=(u^d-1)/(u-1)$. The point stabilizer contains
  the parabolic unipotent radical and the embedded
  $\mathrm{SL}(d-1,u)$ by **Lemma 3.2(5)(a)** (the
  other alternatives in Lemma 3.2(5) have $r\le5$).
  By **Proposition 2.11** for points (and projective
  duality for hyperplanes), the stabilizer is transitive
  outside its block. Thus any cross edge forces
  $k\ge N-2r>q+1$, since $r<p$.

The exceptional sets for nonquasiprimitive, primitive
and imprimitive quasiprimitive actions together still
have size $o(X/\log X)$. The almost-prime lower bound
therefore supplies infinitely many orders with no
transitive candidate.

## Independent route via the non-Cayley spectrum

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

We do not use a factorwise congruence theorem.
The argument via primitive and imprimitive actions
does not impose any congruence classes on $r,p$.
