# Infinitely many Cayley deficit-two orders at plane gaps

**Theorem.** For infinitely many $q=740+1764j$,
every simple undirected $C_4$-free Cayley graph on
$N=q^2+q+2$ vertices has degree at most $q-2$.
In fact the set of such $q\le X$ has size
$\gg X/\log X$. These are deficit-two orders
within Cayley graphs since $\lfloor\sqrt N\rfloor=q$.
They lie on the [Bruck–Ryser two-order gap progression](PARTIAL552.md#3-the-progression).
This does not assert the same for all vertex-transitive graphs.

## Almost primes and the regular group

Write $F(j)=N/2$, the primitive irreducible
quadratic with positive leading coefficient and no
fixed prime divisor checked in [symmetric_forcing.md](symmetric_forcing.md).
Its discriminant is $-7\cdot882^2$. Outside the
primes dividing twice its leading coefficient
or its discriminant, its root count is
$1+\chi_{-7}(p)$, with $\chi_{-7}$ the quadratic
Dirichlet character. Thus the Euler product
$\Gamma_F$ in Lemke Oliver's Theorem 1 is nonzero:
the good-prime factors differ from
$1-\chi_{-7}(p)/p$ by $O(p^{-2})$, and the
remaining factors are positive by the absence
of fixed prime divisors. The character product
converges to $1/L(1,\chi_{-7})>0$ by the prime
number theorem in fixed progressions.
The quantitative quadratic almost-prime theorem
([Lemke Oliver, *Almost-primes represented by quadratic
polynomials*, Acta Arith. 151, Theorem 1 and its
proof in §2](https://doi.org/10.4064/aa151-3-2),
generalizing [Iwaniec](https://doi.org/10.1007/BF01578070))
gives $\gg X/\log X$ terms with $q\le X$ for which
$F(j)$ is prime or a product of two distinct primes.
The displayed statement of Theorem 1 gives
infinitude; the stronger bound comes from the
positive sieve lower bound in §2.3 and the
negligible nonsquarefree contribution in §2.1
(take $\lambda>2$ sufficiently close to two).
Thus there are $\gg x/\log x$ such indices
$j\le x$; substitute
$x=\lfloor (X-740)/1764\rfloor$. It does not
require a lower bound on the largest prime factor
of an almost-prime value.

Every group $G$ of order $N\equiv2\pmod4$ has an
index-two subgroup $H$: in the regular action an
involution is an odd permutation, so the sign
character is onto. If $|H|$ is prime then $H$ is
abelian. If $|H|=rp$ with primes $r<p$ and
$r\nmid p-1$, Sylow counts show that both Sylow
subgroups of $H$ are normal and hence commute.
In these cases $H$ is abelian, acts semiregularly
with two fibers, and the two-path bound in
[symmetric_forcing.md](symmetric_forcing.md)
excludes degree at least $q-1$. This applies to
the given Cayley presentation, without assuming
its regular group is unique.

Explicitly, let the inverse-closed generating
set exclude the identity and have $a$ generators
in $H$ and $b$ outside. Then $a\le2$:
two different inverse pairs in the abelian
subgroup give four distinct cycle vertices
$1,x,xy,y$. This includes self-inverse
generators. Each outside neighbor of the
identity has $b-1$ neighbors in $H$ other than
the identity, and each inside neighbor has
$a-1$. The endpoints must be distinct, since
two different intermediate vertices for the same
nonreturning endpoint would give a four-cycle.
Hence $a(a-1)+b(b-1)\le |H|-1$.
For $q\ge740$, $a+b\ge q-1$ would give
$b\ge q-3$ and $(q-3)(q-4)>(q^2+q)/2=|H|-1$.
A four-cycle here need not be induced, as in
Mathlib's `(cycleGraph 4).IsContained`.

It remains to discard $r\mid p-1$. Even in this
case an order-$p$ subgroup acts semiregularly
with $2r$ fibers, so the same bound excludes
degree at least $q-1$ when $(2r+3)^2\le q+10$.
We show there are only $o(X/\log X)$ remaining
exceptional $q\le X$ with
\[
 N=2rp,qquad r<p,qquad r\mid p-1,qquad
 q+10<(2r+3)^2.
\]
For each prime $r$ here, $q<9r^2$ (as $r\ge3$)
and $q^2+q+2\equiv2r\pmod{r^2}$. The congruence
has at most two solutions modulo $r^2$: modulo $r$
its discriminant is $-7$ and $r\ne7$ since
$q\equiv5\pmod7$. Thus all roots are simple and
lift uniquely. There are at most 18 such positive
$q$ per $r$. For fixed $0<\eta<1$, the primes
$r\le\eta X$ account for at most
$18\pi(\eta X)\ll\eta X/\log X$ as $X\to\infty$,
with an absolute implied constant.

For $r>\eta X$, the positive integer $t=(p-1)/r$
is bounded in terms of $\eta$. For each fixed $t$
the equation $q^2+q+2=2r(tr+1)$ becomes
\[
 (4tr+2)^2-2t(2q+1)^2=14t+4.
\]
If $2t$ is a square, factoring gives finitely
many integer solutions. Otherwise there are
$O_t(\log X)$ solutions of the displayed form:
multiply each positive $x+y\sqrt{2t}$ of norm
$14t+4$ by a power of a fixed positive integral
Pell unit $\epsilon>1$ of norm one to land in
$[1,\epsilon)$. Its conjugate is then bounded,
so there are only finitely many normalized integer
pairs. Each pair gives $O_t(\log X)$ values up to
$x+y\sqrt{2t}=O_t(X)$. Here $x=4tr+2$ and $y=2q+1$;
$r<q+1$ follows from $r<p$.
The exceptional count is therefore
$O(\eta X/\log X)+O_\eta(\log X)$. Taking
$X\to\infty$ and then $\eta\to0$ proves the
little-oh bound and the theorem.

## What the large-prime lift alone gives

If $p>q+3$ divides $N$, then $p^2>N$. In a regular
group of order $N=mp$, Sylow's theorem makes the
order-$p$ subgroup $P$ unique and characteristic:
the Sylow count divides $m<p$ and is $1\bmod p$.
In the full transitive automorphism group the
Sylow count need not divide $m$.

For any semiregular cyclic action of order $p$, let
$M_{uv}$ count the neighbors in fiber $v$ of a
fixed vertex in fiber $u$. All $p$ shifts are
available for endpoints in a distinct fiber,
whereas just $p-1$ are available in the starting
fiber after excluding immediate returns. In a
$k$-regular lift, the full quotient tests are
\[
 (M^2)_{uv}\le p\quad(u\ne v),\qquad
 (M^2)_{uu}-k\le p-1.
\]
With normal $P$ in a Cayley graph, these are the
coefficient bounds for the convolution of the
generator multiplicities on $G/P$; they do not
check whether the actual products have distinct
shifts. For example, at $j=50$, $q=88940$,
$p=14278723$ and $m=554$. A circulant quotient
profile with no internal edges passes all the
tests: on $\mathbb Z_{554}$ assign weight 161 to
residues $48$ through $506$, weight 160 to other
nonzero residues, and weight zero to zero.
The row sum is $q-1$. This is a feasible profile
of counts, not a lift or a Cayley witness.

There are extra restrictions from the conjugation
action $G\to\operatorname{Aut}(P)$, whose image
order divides $\gcd(m,p-1)$. If this action is
trivial, any two generators in the same coset
commute and thus must be equal or inverse, giving
$k\le2m$. If the image order is even, every
involution acts by inversion (the kernel has odd
order, since $2$ exactly divides $N$). Conjugating
one involution by $P$ gives $p$ distinct involutions.
No involution can occur as a nonreturning two-step
endpoint from the identity: an ordered product
$ab$ representing it also has representation
$b^{-1}a^{-1}$ in the inverse-closed generating
set, and the two pairs coincide only for a return.
Thus there are at most $N-1-k(k-1)\le 4q-1$
involutions if $k\ge q-1$. In particular if
$p>4q-1$ and $\gcd(m,p-1)=2$, both the trivial
and nontrivial actions are excluded for the
progression ($2m<q-1$). This does not dispose
of general nontrivial odd images. The infinite
Cayley theorem above uses almost primes and the
index-two subgroup instead of relying on the
prime threshold alone.
