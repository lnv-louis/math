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

## A large orbit need not be semiregular

For either $s=1$ or $2$, put $N=q^2+q+1+s$ with
$q\ge11$. In a simple $C_4$-free graph of minimum degree
at least $q-1$, any set $U$ whose induced graph has
average degree at most two has size $L$ satisfying
\[
 L^2\le (6q+s-10)L+(q+2)N.
\]
In particular $L\le q^{3/2}+O(q)$. This applies to every
cycle of every automorphism, even when the other cycles
have different lengths, and to every orbit of an abelian
automorphism subgroup, even when it has stabilizers.
Indeed, a transitive abelian action on one orbit becomes
regular after factoring out the stabilizer, so the
induced graph is abelian Cayley and has degree at most
two by the argument above.

To prove the bound, a vertex of degree $\Delta$ gives
at least $\Delta(q-2)$ distinct nonreturning two-path
endpoints, hence $\Delta\le q+3$. Let $d$ be the average
number of outside neighbors per vertex of $U$. Then
$q-3\le d\le q+3$, so a nonempty $U$ is proper.
Writing $c_v=|N(v)\cap U|$ for $v\notin U$, there are
$Ld=\sum c_v$ edges leaving $U$. Each ordered pair of
distinct vertices of $U$ has at most one common neighbor,
so Cauchy–Schwarz gives
\[
 \frac{(Ld)^2}{N-L}-Ld
 \le\sum_{v\notin U}c_v(c_v-1)\le L(L-1).
\]
Divide by $L$ and use $d\ge q-3$, $d-1\le q+2$ to get
$(q-3)^2L\le(N-L)(L+q+2)$, as claimed.

Consequently, for fixed $K$ there is no automorphism
with even one cycle of length at least $N/K$ for
sufficiently large $q$. More generally if a group has
at most $K$ vertex orbits and an abelian subgroup of
index $I$, the subgroup has at most $KI$ orbits, so
$KI\ge (1-o(1))\sqrt q$. Thus a bounded number of
orbits and a bounded abelian index are incompatible.
The number of orbits of a general group alone does
not bound the internal degree of an induced orbit,
which is the extra ingredient used here.

**Almost-prime consequence for arbitrary semiregular groups.**
Use the same squarefree almost-prime subfamily as in
[the Cayley proof](cayley_forcing.md). When $N=2p$
or $N=2rp$ with $r\nmid p-1$, every group whose order
divides $N$ has an abelian subgroup of index at most two:
for even order use the index-two sign kernel of its
regular action, and the odd part is cyclic by the Sylow
counts. Hence a semiregular group with $b$ orbits forces
an abelian orbit of length at least $N/(2b)$, giving
$b\ge (\tfrac12-o(1))\sqrt q$. When $r\mid p-1$,
the terms with $(2r+3)^2>q+10$ contribute only
$o(X/\log X)$ by the exceptional count there. At the
other terms, if the group's order is divisible by $p$,
its semiregular element of order $p$ contradicts
bounded-quotient packing with $2r$ fibers. If its order
is not divisible by $p$, then $b\ge p>\sqrt{N/2}$.
Thus the same asymptotic lower bound on $b$ holds at
$\gg X/\log X$ parameters $q\le X$, without assuming
the semiregular group is abelian.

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

## Prime factors on the Bruck–Ryser progression

Put $q=740+1764j$, $j\ge0$. The polynomial to which
one should apply a largest-prime-factor theorem is
\[
 F(j)=N/2=1555848j^2+1306242j+274171.
\]
The removed factor $2$ is fixed: $q\equiv0\pmod4$,
so $N\equiv2\pmod4$. The leading coefficient has
only prime divisors $2,3,7$, and the constant term is
nonzero modulo each. Thus $F$ is primitive and has
no fixed prime divisor: for any other prime the
nonzero quadratic has fewer roots than residue
classes. Its discriminant is $-7\cdot882^2$, so
$F$ is irreducible over $\mathbb Q$, hence in
$\mathbb Z[X]$. In particular, it is unnecessary
to assume that $740$ and $1764$ are coprime, or
that prime values of $F$ occur infinitely often.

[Tenenbaum, *Sur une question d'Erdős et Schinzel, II*,
Invent. Math. 99 (1990), Theorem 2, p. 216](https://doi.org/10.1007/BF01234418)
applies directly to this reparametrized irreducible
polynomial. For every $0<\alpha<2-\log 4$ and all
sufficiently large $x$, the product of $F(j)$ for
$1\le j\le x$ has a prime factor greater than
$x\exp((\log x)^\alpha)$. The index furnishing
this prime must be unbounded, and $j\le x$ gives
the same lower bound with $j$ in place of $x$.
Consequently $P^+(N)/q$ is unbounded along the
progression. Thus at infinitely many indices we
have $p>q+3$, and any vertex-transitive candidate
at one of those indices would admit a semiregular
prime-order subgroup.

**The large-prime bound alone does not give infinitely
many exclusions.** For the packing criterion
above, the exact test after substituting $b=N/p$ is
\[
 q^2-q(b^2+6b-1)+4b^2+3b+2>0.
\]
For growing $q$ this requires $b\le(1+o(1))\sqrt q$,
equivalently $p\ge(1-o(1))q^{3/2}$. For example
$p\ge N/(\sqrt{q+10}-3)$ suffices. If this holds
infinitely often, it yields infinitely many
deficit-two orders within vertex-transitive graphs
(no minimum degree at least $q-1$), since
$\lfloor\sqrt{N}\rfloor=q$ and $p>q+3$ eventually.
The linear-scale bound only supplies the group action,
not the contradiction.

The power-scale literature does not bridge this
gap. Completing the square gives
$4N=(3528j+1481)^2+7$, with the argument still
restricted to a residue class. [Hooley (1967)](https://doi.org/10.1007/BF02395047)
and [Deshouillers–Iwaniec (1982)](https://doi.org/10.5802/aif.891)
give exponents about $1.1001$ and $1.2024$ in
the unrestricted square-shift setting (the latter
states its theorem for $n^2+1$ and notes the
extension to $n^2-D$). [Dartyge (1996)](https://doi.org/10.4064/aa-76-3-199-226)
treats $n^2+1$ with almost-prime arguments.
[De la Bretèche–Drappeau (2020), Theorem 1.2](https://ems.press/journals/jems/articles/16725)
gives $1.2182$ for unrestricted $n^2-D$.
[Merikoski (2023)](https://doi.org/10.4171/JEMS/1216)
gives $1.279$ for $n^2+1$; even the $1.3$ of
[Pascadi (2026)](https://doi.org/10.1017/fmp.2026.10025)
for $n^2+1$ or the $1.312$ of the
[Grimmelt–Merikoski preprint](https://arxiv.org/abs/2505.00493)
for square-shift polynomials falls short of $3/2$.
No transfer of these exponents to this residue class is
being assumed.

For Cayley graphs, [an almost-prime argument](cayley_forcing.md)
does give infinitely many deficit-two orders on this
progression without improving the largest-prime-factor bound.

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
nontrivial normal $2$-subgroup: since $2$ exactly
divides $N$, the following normal Sylow argument
makes it central of order two.

## Combining medium primes

In a faithful transitive action on a connected
$C_4$-free graph, every normal abelian subgroup $A$
is semiregular. Its orbits have equal size by
normality, so point stabilizers $A_u,A_v$ have equal
order. If adjacent $u,v$ have distinct stabilizers,
then $A_u v$ and $A_v u$ each have size at least two
and are in disjoint $A$-orbits (abelianness makes
stabilizers equal within an orbit). Commutativity
implies that every point in one of these two sets
is adjacent to every point in the other, a
contradiction. Connectedness makes all stabilizers
equal, and faithfulness makes them trivial.

If $p$ divides $N$ but $p^2$ does not, any nontrivial
normal $p$-subgroup is cyclic of order $p$: apply
the preceding lemma to its nontrivial characteristic
center. The center has order $p$ by semiregularity.
The entire subgroup has orbits of size $p$ by
normality, and on each of these the transitive center
has centralizer $C_p$ in the symmetric group. Thus
the entire subgroup acts on each orbit as the
center, and faithfulness embeds it into a product
of copies of $C_p$; it is abelian and equals its
center. Distinct normal prime-order subgroups
commute, so their product is cyclic and normal.
Its full order, not just its largest prime factor,
can be used as the fiber size in the packing test.

For example, at $q=4268$ the primes $431,919$ are
both below $q-1$, yet their product gives $46$ fibers
and violates packing. This excludes a transitive
candidate if these Sylow subgroups are normal in
a transitive group, or if there is a semiregular
abelian subgroup of that order by other means.
In particular it excludes every Cayley graph at
that order: the sign of the regular action is
nontrivial (an involution swaps an odd number of
pairs), so its kernel has order $23\cdot431\cdot919$.
For each of those primes, the only divisor of the
product of the other two congruent to $1$ modulo
that prime is $1$. Sylow's theorem therefore makes
the kernel cyclic. The Sylow counts here use the
order of a regular group; they cannot be applied
to the unknown order of an arbitrary transitive
automorphism group. Prime factors of $N$ alone
do not supply commuting, semiregular actions.

This proves the proposed plane-forcing implication
under those symmetry and arithmetic hypotheses by
ruling out its graph premise regardless of plane
existence. It covers every vertex-transitive candidate
at $q=20$, not just Cayley graphs. The separate
[almost-prime classification argument](vt_nonsolvable.md)
gives an infinite result for vertex-transitive graphs.
The packing argument here gives no exclusion for general
few-sheet lifts with many fibers or for arbitrary groups
with a bounded number of orbits.
