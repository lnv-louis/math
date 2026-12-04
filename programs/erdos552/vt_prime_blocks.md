# Prime blocks in vertex-transitive four-cycle-free graphs

**Theorem.** There are $\gg X/\log X$ parameters
$q\le X$ on $q=740+1764j$ for which every simple
$C_4$-free graph on $q^2+q+2$ vertices admitting a
solvable transitive group has degree at most $q-2$.
The stronger pointwise result below at nonresonant
semiprime orders uses only a transitive action with
a normal cyclic subgroup of odd prime order.

Let a group $G$ act faithfully and transitively on a
connected simple $C_4$-free graph. Suppose a normal
subgroup $K$ has orbits of prime size $p$. All of the
following concern the specified transitive group,
not the order of the full automorphism group.

## Faithfulness and the prime-degree dichotomy

**The action of $K$ on each orbit is faithful.**
Let $K_U$ be the kernel of the action on an orbit
$U$. If $U,W$ are joined by an edge and $K_U$ acts
nontrivially on $W$, its image there is a nontrivial
normal subgroup of a transitive group of prime
degree. Its orbits in $W$ must have equal size, hence
it is transitive. The edge then joins its endpoint
in $U$ to all of $W$; transitivity of $K$ on $U$
gives a complete bipartite graph between $U$ and $W$.
This contains a four-cycle. Thus $K_U\subseteq K_W$,
and interchanging the orbits gives equality.
Connectedness propagates equality and the common
kernel is trivial.

By [Burnside's prime-degree theorem in affine form](https://doi.org/10.1007/s00013-005-1421-z),
either $K$ is doubly transitive on every orbit, or
its action embeds in $\operatorname{AGL}(1,p)$.
The orbits have equivalent action types since $K$
is normal in $G$. In the affine case $K$ has a unique
order-$p$ Sylow subgroup $P$, so $P$ is normal in $G$,
acts regularly on each orbit, and $|K/P|\mid p-1$.

**The doubly transitive case has a stronger
degree bound than general cyclic packing.** Suppose
$p\ge5$ and there are $b\ge2$ orbits. There are no
edges within an orbit, since otherwise double
transitivity gives a complete graph. Every pair of
orbits induces a bipartite graph of some common
degree $d$ on both sides. Fix an orbit $U$. If
$d\ge2$ to another orbit $W$, every pair in $U$
has exactly one common neighbor in $W$: some pair
has one, and $K$ is doubly transitive on $U$.
Counting pairs at vertices of $W$ gives
$d(d-1)=p-1$. No other orbit can have degree at
least two to $U$, as that would supply a second
common neighbor for every pair. Thus the full
degree satisfies
\[
 k\le b-2+\left\lfloor\frac{1+\sqrt{4p-3}}2\right\rfloor.
\]
In particular at $N=q^2+q+2$, $q\ge35$ and $p>4q$,
we have $b<(q+2)/4$ and $p\le N/2$, so
$k<b-1+\sqrt p<(q+2)/4-1+5(q+1)/7<q-1$.
A transitive candidate at those orders with such
a prime-orbit normal subgroup must therefore be
in the affine case. The large-prime theorem
supplies $p>4q$ infinitely often on the progression,
but it does not supply the normal subgroup.

## Lifting a second prime from the quotient

Suppose instead that $K$ is the kernel of the action
of $G$ on a block system of prime size $p$ and is
transitive on each block. In the affine case just
proved, $C=C_G(P)$ satisfies $C\cap K=P$: on a
block the centralizer of the regular $C_p$ is
$C_p$, and this action is faithful.
Let $\bar G=G/K$ act on the blocks. If $\bar G$
contains a semiregular subgroup $L$ of prime
order $s$ with $s\nmid p(p-1)$, its preimage $B$
satisfies $|B:(B\cap C)|\mid p-1$, so $B\cap C$
still maps onto $L$ and has order $ps$.
The subgroup $P$ is central in it, and the
quotient by $P$ is cyclic, so $B\cap C$ is abelian.
It acts semiregularly on the original graph:
a vertex stabilizer must project to a block
stabilizer in $L$, then lie in the semiregular $P$.
The abelian packing bound can therefore use
fibers of size $ps$.

For finding $L$, the simple graph on blocks
(adjacency records at least one edge) has codegree
at most $p$. In fact a common neighboring block
of two other blocks gives a two-edge path from any
fixed vertex of the first into the second, by
transitivity of $K$ on the first and middle
blocks. Different middle blocks have to give
different endpoints in the second block.
Consequently, if a nontrivial normal elementary
abelian $s$-subgroup of $\bar G$ has $s>p$ and
$s$ divides the number of blocks only once, it
is semiregular of order $s$. Its point orbits
have size $s$. Distinct stabilizers at adjacent
blocks have index $s$ and, by commutativity, would
give a $K_{s,s}$ in the graph on blocks, contradicting
the codegree cap. Connectedness and faithfulness
then force trivial stabilizers.

## Solvable transitive actions at almost-prime orders

**Every transitive group of degree $2s$, for $s$ an
odd prime, has a semiregular subgroup of order $s$.**
A Sylow $s$-subgroup cannot fix a point: the
orbit–stabilizer formula gives the point stabilizer
an $s$-part strictly smaller than the group's.
As $s^2>2s$, the Sylow subgroup has two orbits,
both of size $s$. Its faithful action embeds in
the product of the two cyclic order-$s$ images
on the orbits. An element outside both orbit
kernels exists (two proper subgroups do not
cover a group); it generates the desired subgroup.

Now take $N=2rp$ with odd primes $r<p$ and
$r\nmid p-1$. At the degree threshold under
consideration the graph is connected: from
one vertex of a component, the two-path bound
forces at least $1+(q-1)(q-2)$ vertices in that
component, more than $N/2$ for $q\ge740$.
If $G$ has a normal cyclic
subgroup of order $r$ or $p$, use its orbits
as the first blocks. The block kernel is
transitive and faithful on each block, and
normalizes its regular cyclic subgroup, so it
acts affinely. The quotient has degree twice
the other odd prime, so the preceding Sylow
argument gives $L$. The divisibility condition
for lifting is satisfied in either order.
Thus the lifted abelian subgroup of order $rp$
has two fibers, excluding degree at least
$q-1$ on the progression.

If $G$ is solvable, a nontrivial minimal normal
subgroup is elementary abelian. It acts
semiregularly by the normal abelian subgroup
lemma in [symmetric_forcing.md](symmetric_forcing.md).
Since $N$ is squarefree, it has prime order.
If this prime is odd the previous paragraph
applies. Otherwise this is a central $C_2$,
whose orbits have size two. The block kernel
is exactly $C_2$ by faithfulness on each block.
The induced group on the $rp$ blocks is
solvable and transitive. A nontrivial minimal
normal subgroup there is elementary abelian
of prime power order, with prime $s\in\{r,p\}$
since its equal orbit sizes divide $rp$.
Because $s>2$, the quotient codegree argument
makes it semiregular of order $s$. Its preimage
in $G$ is abelian (central kernel $C_2$ and
cyclic quotient); its unique order-$s$
subgroup is therefore normal in $G$. This gives
the required odd first block size, and excludes
degree at least $q-1$ without any parity
restriction on the degree.

Finally, use the same squarefree almost-prime
orders and exceptional count as in
[cayley_forcing.md](cayley_forcing.md). When
$N=2p$ the previous large-prime packing test
already applies to all vertex-transitive graphs.
In the semiprime cases with $r\mid p-1$ and
$(2r+3)^2\le q+10$, we have $p=N/(2r)>q+3$
for $q\ge740$, and the large-prime test also
applies to all vertex-transitive graphs. All
other semiprime cases except $o(X/\log X)$
have $r\nmid p-1$ and were just handled for
solvable transitive actions. A hypothetical
vertex-transitive graph at these parameters
must have **no** solvable transitive subgroup;
the argument does not force the full transitive
group to have an odd-order normal subgroup.
