# What polarity stability can and cannot give for #552(ii)

For $N$ vertices, the complement of a graph with minimum degree at
least $N-n$ has maximum degree at most $n-1$. Thus
$R(C_4,K_{1,n})\le N$ is equivalent to nonexistence of a $C_4$-free
graph on $N$ vertices with minimum degree at least $N-n$.
For a saving $c>0$, put $N=\lfloor n+\sqrt n-c\rfloor$, $d=N-n$, and
$\rho=\sqrt n-c-d\in[0,1)$. The target is exactly

$$N=d^2+(2c+2\rho+1)d+(c+\rho)^2,\qquad \delta(G)\ge d.$$

The two-step count only gives $N\ge d(d-1)+1$. An edge-based proof
would need $\operatorname{ex}(N,C_4)<Nd/2$. For fixed $c$,

$$ Nd/2=\tfrac12 N^{3/2}-(c/2+\rho/2+1/4)N+O_c(\sqrt N). $$

## Known stability regimes

* Brown and Erdős–Rényi–Sós give the polarity lower construction at
  $N=q^2+q+1$. [Füredi](https://www.renyi.hu/~furedi/PUBS3/furedi_148_C4-free_JCTB1996.pdf)
  gives the upper bound $M_q=q(q+1)^2/2$ there for $q\ge14$,
  extending his [1983 even-order result](https://doi.org/10.1016/0095-8956(83)90018-7).
  Füredi's [1988 manuscript](https://www.renyi.hu/~furedi/) (listed as
  148c) gives the extremal characterization for sufficiently large
  $q$. It does not apply to arbitrary graphs with minimum degree near
  $q$.
* [He–Ma–Yang, Theorem 3.1](https://arxiv.org/html/1912.00986#S3.Thmthm1):
  for any fixed $0<a<1$ and all sufficiently large even $q$, a
  $C_4$-free graph on $q^2+q+1$ vertices with at least $M_q-aq/2$
  edges extends by adding edges to a unique polarity graph of order
  $q$. Their own example at $M_q-q+1$ has a degree-1 vertex and does
  not answer the high-minimum-degree question.
* At $q^2+q$ for even $q$,
  [Firke–Kosek–Nash–Williford](https://arxiv.org/abs/1201.4912) give
  $\operatorname{ex}(q^2+q,C_4)\le M_q-q$. The [Sun
  preprint](https://hexagonmath.org/pdf/2611.00176v1) claims completion
  to a one-point deletion of an orthogonal polarity graph at
  $M_q-q-b$ edges for even $q\ge 10^{18}(b+1)^{16}$. Neither is
  a stability statement at an edge deficit proportional to $N$.
* [Ma–Yang](https://arxiv.org/abs/2107.11601), Theorems 1.2, 1.3 and
  1.5, sharpen the edge bound between plane orders. Their
  positive-density estimate can subtract $\epsilon N$ from
  $N^{3/2}/2+N/4$ with $\epsilon<0.075$, not enough for the
  displayed edge test even for $c=0$. The local bounds are likewise
  above $N^{3/2}/2-N/4$ at leading linear order: on the deletion
  side Theorem 1.3 subtracts $0.92rq$ from $M_q$ for $r\le0.01q$;
  on the addition side Theorem 1.5 has upper bound at least
  $N(q+1)/2$ for $r\le0.6q$.

In particular, take an integer $k\ge1$ and put
$n=q^2+k+1$. For large $q$, the saving-$k$ test is
$N=q^2+q+1$, $d=q-k$. The minimum-degree promise alone gives only
$e(G)\ge N(q-k)/2$, below the He–Ma–Yang threshold by a quadratic
amount: $M_q-N(q-k)/2=(q^2+kN)/2$. Neither taking $q$ even nor
choosing a $q$ with no plane bridges this gap.

The standard incidence graphs of generalized polygons do not
provide witnesses at the target density. A bipartite $C_4$-free
graph of minimum degree $d\ge1$ needs at least $1+d(d-1)$ vertices
in **each** part, by disjoint two-step neighbourhoods. This
obstruction applies to incidence graphs, not to arbitrary quotients
or other nonbipartite constructions.

## Counterexamples to same-order completion

Let $r=7^{6j+1}$ and $q=r-1$. Then $q\equiv2\pmod4$ and
$q\equiv6\pmod9$; in particular $q$ is not a sum of two squares.
[Bruck–Ryser](https://www.erdosproblems.com/723) rules out a plane
of order $q$. Nevertheless in the polarity graph of
$\mathrm{PG}(2,r)$ take two pencil lines through an absolute point,
including its polar line. They contain $2r+1$ points. Delete $2r$
of those points, including both poles. By the
[pencil argument](ENVELOPE.md#a-pencil-deletion-bound), at most two
neighbours of each surviving vertex were removed. The result has
$r^2-r+1=q^2+q+1$ vertices and minimum degree at least $r-2=q-1$.
For every fixed $k\ge1$ it satisfies the saving-$k$ witness
requirements at $n=q^2+k+1$ for all sufficiently large $j$.
Thus an exact-order completion theorem at this minimum degree is
false, even at infinitely many even orders known not to admit
planes. This example comes from a plane one order larger, so it
does not refute completion to a nearby plane.

## A sufficient localized statement

It would suffice to establish the following for every integer
$k\ge1$: there is a finite $B(k)$ such that for all sufficiently
large even $q$, any $C_4$-free graph on $q^2+q+1$ vertices with
minimum degree at least $q-k$ embeds into a polarity graph of
**prime-power** order $r\le q+B(k)$. Vertex count already forces
$r\ge q$. For any fixed $B(k)$, infinitely many even $q$ have no
prime power in $[q,q+B(k)]$: prescribe two distinct odd prime
divisors for each $q+i$ using disjoint primes and the Chinese
remainder theorem. Such $q$ would then supply infinitely many
savings of size $k$. It would also suffice to prove completion to
arbitrary plane orders in that window and independently exclude
planes admitting polarities throughout infinitely many such windows.

These alternatives are not equivalent without additional input:
the [prime-power conjecture for finite projective planes](https://www.erdosproblems.com/723)
is open, and Bruck–Ryser alone does not rule out all orders in a
consecutive interval. The localized completion statement is not
established by the surveyed results. The counterexample shows
that $B(k)=0$ is impossible, not that all finite $B(k)$ fail.
For a finite example away from exact plane orders, the envelope peak
$n=7968$ and $c=7$ give $N=8050$ and $d=82$. An ambient plane would
need order at least 90 by vertex count; the first prime power is
97, so a prime-power completion bound $r\le d+14$ at this specific
pair would suffice. No cited theorem supplies that bound.
