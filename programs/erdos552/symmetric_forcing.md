# An obstruction for symmetric graphs at the first late order

Let $N=q^2+q+2$. Assume a simple $C_4$-free graph
on $N$ vertices has minimum degree at least $q-1$
and a semiregular abelian automorphism group with $b$
vertex orbits. All fibers have size $f=N/b$.

**Bounded-quotient obstruction.** For $q\ge4$, the
case $b=1$ is impossible. For $b\ge2$, a necessary
condition is
\[
  \frac{(q-3)^2}{b-1}-(q-3)\le \frac{N}{b}-1.
\]
In particular there are no such graphs for
$(b+3)^2\le q+10$. For each fixed bound on the number
of fibers, this excludes the corresponding abelian
lifts for all sufficiently large $q$, including on
the two-order Bruck–Ryser progression. It does not
assume that the quotient is simple.

For the proof, identify each fiber with the group via
the action. Inside a fiber the generator set is
inverse-closed. Steps $a,b$ in different inverse
pairs produce the four distinct vertices
$0,a,a+b,b$ of a four-cycle. Thus the internal
degree is at most two, which already deals with
$b=1$. Now choose a fiber $u$, and let $m_{uv}$
count the matchings between $u$ and another fiber
$v$. Returning to $u$ along two different matchings
through $v$ yields $m_{uv}(m_{uv}-1)$ distinct
ordered two-step paths from a fixed vertex of $u$.
The endpoints of all such paths, over all $v$,
must be different nonstarting vertices of $u$.
So $\sum_{v\ne u}m_{uv}(m_{uv}-1)\le f-1$.
The sum of the multiplicities is at least $q-3$;
one may decrease the counts to make this sum exactly
$q-3$ without increasing the sum of the products.
Cauchy–Schwarz gives the displayed inequality.
After multiplying by $b(b-1)$, the difference of its
left and right sides is
\[
 q^2-q(b^2+6b-1)+4b^2+3b+2.
\]
This is positive when $(b+3)^2\le q+10$.

**Vertex-transitive consequence.** Suppose $q\ge7$
and $N$ has a prime divisor $p>q-1$ for which the
displayed inequality fails at $b=N/p$. There is
no vertex-transitive $C_4$-free graph on $N$ with
minimum degree exactly $q-1$. In particular this
holds at $q=20$, where $N=422=2\cdot211$.

Indeed a vertex-transitive candidate is $(q-1)$-regular.
It is connected: every component would have at least
$(q-1)(q-2)+1$ vertices by the two-path bound, and twice
this quantity exceeds $N$ for $q\ge7$. Transitivity and
orbit–stabilizer imply $p\mid |\operatorname{Aut}(G)|$,
so Cauchy's theorem gives an automorphism of order $p$.
If it fixed a vertex it would permute its $q-1<p$
neighbors with all orbit sizes one and hence fix them.
Connectedness would then make it the identity. Its
cyclic subgroup is therefore semiregular, with $N/p$
fibers, and the bounded-quotient obstruction applies.
The same reasoning excludes a not necessarily
transitive graph of minimum degree at least $q-1$,
maximum degree below $p$, and automorphism-group order
divisible by $p$ under that arithmetic condition.
For $q\ge10$ the two-path bound gives maximum degree
at most $q+3$: from a vertex of degree $\Delta$ there
are at least $\Delta(q-2)$ distinct endpoints of
nonreturning two-edge paths. Thus at each of the
checked Bruck–Ryser gaps $q=20,68,76,132,140,740$,
where $p=N/2$ is prime and exceeds $q+3$, the
exclusion applies even at minimum degree **at least**
$q-1$. The large-prime criterion need not hold on
the progression: $q=4268=740+2\cdot1764$ gives
$N=2\cdot23\cdot431\cdot919$, with every prime
factor below $q-1$.

**Central-involution obstruction.** If $q$ is a
positive multiple of four, no graph with the same
order and minimum degree exactly $q-1$ can be
$C_4$-free and admit a transitive group containing a
central involution. This gives an infinite theorem
on the two-order progression, independently of
primality or the number of fibers of the involution.

In fact any central involution of a transitive
permutation group is fixed-point-free: fixing one
vertex would fix its whole orbit under the group.
There are $N/2$ two-point fibers, an odd number.
Between distinct fibers, two matchings would give
a $K_{2,2}$, so at most one can be present.
Transitivity makes the internal edge either
present in every fiber or present in none. If all
are present, any inter-fiber edge together with
its translate and the two internal edges is a
four-cycle, contradicting degree $q-1\ge3$.
If none is present, the quotient is a simple
$(q-1)$-regular graph on an odd number of vertices.
The degree is odd, contradicting handshaking.
In particular a semiregular action with a unique
involution, normalized by a transitive group, also
falls under this obstruction: that involution is
characteristic in the action group and central in
its normalizer.

In fact it suffices that the transitive group contain a
nontrivial normal $2$-subgroup. More generally, in a
faithful transitive action on a connected $C_4$-free
graph of order divisible by $p$ but not by $p^2$, any
nontrivial normal $p$-subgroup $P$ is cyclic of order
$p$ and semiregular. Normality makes all its point
orbits the same size, necessarily $p$. The image of
$P$ on each orbit is a transitive $p$-subgroup of
$S_p$, hence cyclic of order $p$. If two of these
orbit actions have different kernels, the simultaneous
image on their pair is all of $C_p\times C_p$:
the two distinct index-$p$ kernels have an
intersection of index $p^2$. An edge joining those
orbits would then give a $K_{p,p}$ and thus a
four-cycle. Connectedness forces all kernels to be
equal, and faithfulness makes their common kernel
trivial. For $p=2$ the resulting normal order-two
subgroup is central, so the preceding argument applies.

This proves the proposed plane-forcing implication
under those symmetry and arithmetic hypotheses by
ruling out its graph premise regardless of plane
existence. It covers every vertex-transitive candidate
at $q=20$, not just Cayley graphs. It does not prove
forcing for all vertex-transitive graphs along the
progression: the large prime divisor is not guaranteed,
and the argument gives no exclusion for general
few-sheet lifts with many fibers, or for large
automorphism groups without a suitable semiregular
abelian subgroup.
