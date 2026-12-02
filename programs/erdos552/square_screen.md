# What square-order deficits imply

Write $s(n)=R(C_4,K_{1,n})$ and let $\mu(N)$ be the maximum
minimum degree of a $C_4$-free graph of order $N$. Saturation
does not change this maximum. At $N=d^2$, $d\ge2$, the
two-path bound gives $\mu(N)\le d$, and

$$
\mu(d^2)\le d-1 \quad\Longleftrightarrow\quad s(d^2-d)\le d^2.
$$

The star parameter is $d^2-d$, **not** $d^2-d+1$: to force
a star, the degree must be **strictly** less than $N-n$.

| $d$ | $n=d^2-d$ | $s(n)$ | $\mu(d^2)$ | Square deficit |
|---:|---:|---:|---:|---:|
| 2 | 2 | 4 | 1 | 1 |
| 3 | 6 | 9 | 2 | 1 |
| 4 | 12 | 17 | 4 | 0 |
| 5 | 20 | 25 | 4 | 1 |
| 6 | 30 | 37 | 6 | 0 |
| 7 | 42 | 49 | 6 | 1 |
| 8 | 56 | 64–65 | 7–8 | 0–1 |
| 9 | 72 | 81–82 | 8–9 | 0–1 |

The star values use the [Boza tables, §3](https://arxiv.org/html/2409.12770v2#S3),
except for $n=42$, which uses the [Walters et al. result](https://doi.org/10.5281/zenodo.23519149).
For $d=5,8,9$, the lower minimum-degree bounds also follow by
deleting one vertex from witnesses supplied by $s(21)=27$,
$s(57)=66$, and $s(73)=83$, respectively. See also the
[direct certificates at 36 and 49](degree_six.md).

For even prime powers, Parsons's deletion family explicitly
skips $t=d$ in $n=d^2-t$. For odd prime powers $d\ge5$,
the Zhang–Chen–Cheng short deletion runs stop before $t=d$.
The nearby published lower constructions do get
$\mu(d^2)\ge d-1$ for prime powers: use the Parsons witness
at $d^2+1$ in even characteristic and
[Monte Carmelo's lower bound](https://doi.org/10.1016/j.disc.2007.07.022)
at $n=d^2-d+1$ for odd prime powers. Thus at these squares
even a proven deficit of one would not be a deficit of two.
The [even-square regularity and tree-count test](spectral.md)
and the [odd-square cubic factor](odd_square.md) leave open
both the unrestricted square classification and an infinite
family with positive deficit. In particular, the all-powers-of-two
nonexistence statement for $d\ge8$ is the public, conditional
[A-REG hypothesis](https://rjwalters.info/research/2026-erdos85-drop),
not a theorem.

## The constant in part (ii)

For a fixed positive integer $k$, the bound $\mu(d^2)\le d-k$
gives $s(n)\le d^2$ at the largest permitted star size
$n=d^2-d+k-1$. The resulting guaranteed Ramsey saving is

$$
n+\sqrt n-d^2
=k-1+\frac{-d+k-1}{\sqrt{d^2-d+k-1}+d}
\longrightarrow k-\frac32.
$$

For $k=1$ this saving is strictly negative. Infinitely many
deficit-one squares would not by themselves give **any** positive
$c$ in (ii). For $k\ge2$ the saving is strictly greater than
$k-\tfrac32$, since $n>(d-\tfrac12)^2$. Thus infinitely many
deficit-two squares would suffice for $0<c\le\tfrac12$;
the displayed guarantee alone would not suffice for any fixed
larger $c$ infinitely often. At $49$ the exact result
$s(42)=49$ saves $\sqrt{42}-7<0$, not a finite example of (ii).
The public plateau $s(41)=s(42)$ concerns a different question.

[Part (i)](https://lefttosolve.com/p/Erdos552.erdos_552.parts.i)
asks for the exact Ramsey function. The [public review](https://fairtallylabs.com/pilot.html)
of the accepted finite-search reformulation says it gives no
formula or bound; its acceptance neither proves the square
classification nor supplies a positive constant for (ii).

## Arbitrary graph orders and the endpoint

Write $P(c)$ for the fixed-$c$ assertion in (ii). For any order
$N$, the largest star size forced in the complement of every
$N$-vertex $C_4$-free graph is $m=N-\mu(N)-1$, provided $m\ge1$.
In particular $P(c)$ is equivalent to having
infinitely many orders $N$ with $m\ge1$ and
$m+\sqrt m-N\ge c$. Indeed, such orders give $s(m)\le N$ and
unbounded $m$ by the two-path degree bound. Conversely, for
each qualifying $n$ take $N=\lfloor n+\sqrt n-c\rfloor$.
Then $s(n)\le N$, so $m\ge n$, and $m+\sqrt m-N\ge c$.

Let $d=\lfloor\sqrt N\rfloor$. If $\mu(N)\le d-2$, use
$n=N-d+1$. The saving is
$1+\sqrt{N-d+1}-d>1/2$, since
$N-d+1\ge d^2-d+1>(d-1/2)^2$.
Thus infinitely many deficit-two orders imply $P(c)$ for
every $0<c\le1/2$, without restricting to squares.

Conversely, if $P(1/2)$ holds, for each qualifying $n$ take
$N=\lfloor n+\sqrt n-1/2\rfloor$ and $k=N-n$.
For large $n$, $k\ge0$ and $n\ge(k+1/2)^2$, so
$N=n+k\ge k^2+2k+1/4$. By integrality $N\ge(k+1)^2$.
Since $\mu(N)\le k-1$, this gives $\mu(N)\le\lfloor\sqrt N\rfloor-2$
at infinitely many orders. Hence the equivalence holds at
$c=1/2$ (and for the conjunction over $0<c\le1/2$).
For an individual $c<1/2$, the reverse implication does not
follow from this bookkeeping: at $N=d^2+2d$, a bound
$\mu(N)\le d-1$ would give $n=d^2+d$ and savings
$\sqrt{d^2+d}-d$ tending to $1/2$ from below. This is an
arithmetic illustration, not a claim of deficit one at those
orders.

[HalfSaving.lean](HalfSaving.lean) proves the $c=1/2$
equivalence as
`Erdos552.infinitely_many_deficit_two_iff_half_saving`.
It uses Mathlib's `(cycleGraph 4).IsContained`, proves the
strict complement-star threshold as
`Erdos552.complement_star_iff_degree_lt`, and expresses each
bound directly by quantifying over `SimpleGraph (Fin N)`.
On the Ramsey side, an integer order witnessing the bound
must not exceed the real half-saving threshold. From the
same Mathlib revision as [Structure.lean](structure.md), run
`lake env lean /absolute/path/to/math/programs/erdos552/HalfSaving.lean`.
