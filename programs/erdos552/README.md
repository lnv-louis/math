# Erdős #552(ii): jumps of the star–quadrilateral Ramsey number

**Open.** Write $f(n)=R(C_4,K_{1,n})$ with $n$ **leaves**, and $h(n)=f(n)-n$.
[Part (ii)](https://www.erdosproblems.com/552) asks whether for every real $c>0$
there are infinitely many $n$ with $f(n)\le n+\sqrt n-c$.

See [the lower-bound envelope](ENVELOPE.md) for the 10,000-row deficit
census and the polarity-pencil bound in terms of prime-power gaps.
See [the repair tests](REPAIRS.md) for restrictions on adding vertices
to punctured polarity cores in three of those windows.

## SUMMARY

- **Values and jumps.** Checked the exact-value and increment census,
  including the arithmetic for $f(39)=46$, $f(51)=59$, $f(83)\le93$
  and the literature value $f(42)=49$. The earlier unrestricted SAT
  case at 39 timed out; the spectral check closes it. The 111-vertex
  construction gives $f(101)=112$ and $f(91)\ge101$; neither value was
  found in the surveyed sources, which does not establish priority.
  [Census and countermodel](https://github.com/lnv-louis/math/commit/6e9b7fc),
  [census correction](https://github.com/lnv-louis/math/commit/b766369),
  [early SAT](https://github.com/lnv-louis/math/commit/49ee112),
  [spectral certificates](https://github.com/lnv-louis/math/commit/ca63631),
  [value audit](https://github.com/lnv-louis/math/commit/81a3014),
  [111-vertex construction](https://github.com/lnv-louis/math/commit/3cc626b),
  [source audit](https://github.com/lnv-louis/math/commit/2d9dcf9).
- **Jump and deletion bounds.** Lean checks the net-stationary-step
  bounds and a model showing that the cited numeric constraints alone
  do not force savings. Powers of two have a full no-saving square
  block; the odd prime-power shift leaves a gap, with a local numeric
  countermodel. Polarity deletions give lower bounds at $q^2-q+1$ and
  $q^2+q$ under the stated order hypotheses. The omitted shifted index
  saves less than $1/2$, and fixed offsets above prime-power squares
  cannot yield growing savings.
  [Jump lemmas](https://github.com/lnv-louis/math/commit/6e9b7fc),
  [odd gap](https://github.com/lnv-louis/math/commit/2ab354f),
  [deletions](https://github.com/lnv-louis/math/commit/a88f4ce),
  [offset bounds](https://github.com/lnv-louis/math/commit/e029837).
- **Envelope and stability.** The lower-bound envelope through
  $10^4$ peaks at deficit $7.263654418$ at $n=7968$; this is not a
  Ramsey saving. Polarity pencils and prime gaps give
  $D(n)=O(n^{21/80})$; the exponent is already in the 2025 survey
  and the pencil bound follows from a published construction.
  Same-order plane completion fails in an infinite family. The
  $k=1,2$ cap and pencil constraints narrow, but do not prove,
  bounded-window completion. Exact maximum minimum degrees on
  43 and 111 vertices are 6 and 10; a checked 43-vertex graph
  with minimum degree 5 cannot embed in polarity graphs of order
  at most 8. The restricted order-111 search for a similar
  obstruction timed out. Deficit-window repair bounds and examined
  non-plane templates gave no envelope improvement.
  [Envelope](https://github.com/lnv-louis/math/commit/a418b77),
  [provenance and stability](https://github.com/lnv-louis/math/commit/8f5c6d6),
  [near-design bounds](https://github.com/lnv-louis/math/commit/3cc626b),
  [completion obstruction](https://github.com/lnv-louis/math/commit/2d9dcf9),
  [repair bounds](https://github.com/lnv-louis/math/commit/6875084).
- **Upper-bound dead ends and the open case at 83.** At order 92,
  possible degrees are 9–11, the degree-9 count exceeds the
  degree-11 count by at least two, and degree-11 vertices force
  triangles. The extremal edge interval $[452,459]$ does not
  exclude a minimum-degree-9 witness. Restricted polarity searches
  have not produced a witness and cannot prove unrestricted
  nonexistence. The spectral regularity gate cannot reach any
  strict-saving target; neither scan through $10^4$ certified one.
  The local LP, two-edge SDP, and four-vertex flag SDP all admit
  exact feasible vectors at order 92, not graphs. The unrestricted
  cubing search has no checked resolution: $f(83)\in\{92,93\}$.
  No positive saving has been verified here, and the infinitely-many
  savings question remains open.
  [Order-92 structure](https://github.com/lnv-louis/math/commit/5c6d46a),
  [spectral barrier](https://github.com/lnv-louis/math/commit/a07de99),
  [LP, SDP and cubing](https://github.com/lnv-louis/math/commit/587530c),
  [four-vertex flags](https://github.com/lnv-louis/math/commit/140e3c1).

## Checked values and increments

The consecutive exact values from [OEIS A006672](https://oeis.org/A006672),
cross-checked with [Radziszowski, DS1 rev. 18, Table IVa](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf)
and [Boza v2, §3](https://arxiv.org/html/2409.12770v2#S3), are:

| $n$ | Exact $f(n)$, in order |
| --- | --- |
| 1–10 | 4, 4, 6, 7, 8, 9, 11, 12, 13, 14 |
| 11–20 | 16, 17, 18, 19, 20, 21, 22, 23, 24, 25 |
| 21–30 | 27, 28, 29, 30, 31, 32, 33, 35, 36, 37 |
| 31–38 | 38, 39, 40, 41, 42, 43, 44, 45 |

These sources and the recent computations give the following further exact
values. The spectral checks below cover 39 and 51. At 42 we use the
[Walters et al. computation](https://doi.org/10.5281/zenodo.23519149),
with a separate [reproduction](https://erdosproblemaday.com/submission/jhpvtq)
and [preprint verification](https://hexagonmath.org/pdf/2611.00091v2);
we did not replay their SAT proofs. DS1 lists $f(41)=49$.

| $n$ | Exact $f(n)$ |
| --- | --- |
| 39–43 | 46, 47, 49, 49, 51 |
| 45, 47–51 | 53, 55, 56, 57, 58, 59 |
| 55, 57–68, 70 | $n+9$ |
| 73–82 | $n+10$ |

The [order-111 certificate](STABILITY.md#the-first-two-minimum-degree-thresholds)
and Parsons' square-plus-one bound give $f(101)=112$.

**Source audit for $f(101)=112$ and $f(91)\ge101$.**
[Chen–Zhang–Zhang (2025)](https://doi.org/10.11845/sxjz.2024006a)
summarize the small values through 50 in §2, Fig. 1. Their
Theorem 2.1 gives the upper bound 112 at 101, but the
square-plus-one equality in Theorem 2.2 requires a prime-power
square root, and their listed exact-value families do not cover
101 or 91. [Radziszowski's dynamic survey, revision 18](https://doi.org/10.37236/21)
has entries through 41 in §3.3.1, Table IVa; the higher wheel
bounds cited in §4.3(f) stop at wheel order 93 and do not
record the improved bound at star index 91.
The [#552 forum](https://www.erdosproblems.com/forum/discuss/552)
mentions the prime-power families, not either numerical claim.
Thus neither claim was found in these sources, not a claim
of priority. The checked lower bound at 101 supplies the input
to Boza's existing shift at 91.

[check_values.py](check_values.py) prints the full value/increment table. Its
completions are **numeric** models of the listed values, Parsons' upper
bound, Boza's lower bound through 82 (Remark 12), Chen's and Boza's
inequalities, the spectral upper bound at 83, and the lower bounds
from [Noviani–Baskoro, Theorem 1.2](https://doi.org/10.19184/ijc.2016.1.1.2)
for 83–92. The latter bounds are $f(n)\ge n+9$, with $f(87)\ge97$;
their wheel parameter counts vertices, so $m=n+1$. Boza's shift with
$(a,b)=(91,10)$ and $f(101)=112$ also gives $f(91)\ge101$.
The completions are not graph
existence claims for the modeled values. Using $n$ for the left end of a step:

| $f(n+1)-f(n)$ | $n$ (through 91) |
| --- | --- |
| Forced stationary | 1, 41 |
| Forced double | 2, 6, 10, 20, 27, 40, 42 |
| Not fixed by these inputs | 43–46, 51–56, 68–72, 82–91 |
| Forced unit | All remaining steps |

This gives a stationary step at 41 followed by a double at 42, not a
positive saving. Boza's Remark 12 rules out a positive saving
$n+\sqrt n-f(n)$ for every $2\le n\le82$, including unresolved values.
The $n=1$ value also gives no saving. The first index not covered by
this finite exclusion is 83: $92\le f(83)\le93$, and only $f(83)=92$
would yield a saving, of $\sqrt{83}-9$.

### Infinite families near squares

| Hypothesis | $n$ | $h(n)$ |
| --- | --- | --- |
| Prime power $q$ | $q^2$, $q^2+1$ | $q+1$ in both cases |
| Prime power $q\ge3$ | $q^2-2$ | $q+1$ |
| Even prime power $q\ge4$ | $q^2-t$, $1\le t\le q+1$, $t\ne q$ | $q+1$ |
| Odd prime power $q$ | $q^2-t$, $1\le t\le T=2\lceil q/4\rceil$, $t\ne T-1$ | $q+1$ |
| Even prime power $q\ge4$ | $(q-1)^2+t$, $t\in\{-2,0,1\}$ | $q$ |
| Odd prime power $q\ge5$ | $q(q-1)-t$, $t\in\{2,4,\ldots,2\lceil q/4\rceil\}$ | $q$ |
| Odd prime power $q$ | $q^2-q+1$, $q^2-q+2$ | Each in $\{q,q+1\}$ (bounds, not exact in general) |
| $m\ge8$, $m\equiv 2\pmod 6$ (not necessarily a prime power) | $m^2+3$ | $\le m+1$ (upper bound only) |

The first row is [Parsons 1975](https://doi.org/10.1090/S0002-9947-1975-0396317-X);
the third is [Parsons 1976](https://doi.org/10.1007/BF01834128).
[Wu–Sun–Zhang–Radziszowski, Theorem 3](https://www.cs.rit.edu/~spr/PUBL/cws14.pdf)
includes the second row and independently gives most of the third; the
[Erdős forum note](https://www.erdosproblems.com/forum/discuss/552#post-1527)
points to the $q^2-2$ formula. Parsons 1976 already gives the even $t$ in
row four; the odd $t$ and rows five and six are from the two 2017
Zhang–Chen–Cheng papers ([DM](https://doi.org/10.1016/j.disc.2016.12.005),
[FFA](https://doi.org/10.1016/j.ffa.2016.11.012)), as summarized in §2 of the
[Chen–Zhang–Zhang survey](https://doi.org/10.11845/sxjz.2024006a).
The last two rows come from DS1 §3.3.1(d) and [Boza v2, Theorem 4](https://arxiv.org/html/2409.12770v2#Thmtheorem4).
In particular $q^2-q+1$ is exact with excess $q+1$ for even prime powers
$q\ge4$. No exact value or lower bound in these families exhibits a
positive saving. Boza's upper bound has excess $m+1>\sqrt{m^2+3}$,
so it does not establish a saving either. The audited sources did not
give a positive example; this is not a completeness claim.

[Zhang–Broersma–Chen](https://doi.org/10.5614/ejgta.2014.2.2.3) identify $f(n)$
for $n\ge6$ with the Ramsey number of the wheel on **$n+1$ vertices**.
In their notation that wheel is $W_n$; check the order before
transferring results from [Dybizbański–Dzido](https://doi.org/10.37236/641)
or [Wu–Sun–Radziszowski](https://doi.org/10.1016/j.dam.2015.01.003).
[Guantao Chen 1997](https://doi.org/10.1016/0012-365X(95)00340-3)
is the source of $f(n+1)\le f(n)+2$; monotonicity gives the other side.
[Li–Lin–Peng](https://arxiv.org/abs/2108.11201) concern books $B_k$;
their near-square upper bound gives excess $2m$ if transferred via
$K_{1,k+1}\subset B_k$, not a saving for stars. The recent
[bipartite star results](https://doi.org/10.1016/j.disc.2021.112320)
use a different host graph and are not entries in this census.

## What jump counting proves

Let $Z(x,y)$ and $D(x,y)$ count stationary and double steps with indices in
$[x,y)$. Telescoping gives $h(y)-h(x)=D(x,y)-Z(x,y)$, as in
[R1](https://lefttosolve.com/p/Erdos552.erdos_552.parts.ii.R1.H3).
In particular, between prime-power squares $p^2,r^2$, $D-Z=r-p$;
there need not be *any* stationary steps on the strength of that identity.
The global lower and upper bounds from the problem page give
$D(1,N)-Z(1,N)=\sqrt N+O(N^{11/40})$. Thus doubles are infinite, and the two
types have the same density if either density exists.

For any integer $q\ge2$, put $a=q^2$, $b=(q+1)^2$ and
$z(n)=q+1-h(n)$. Then $z(n)=z(a)+Z(a,n)-D(a,n)$. On $a<n<b$,

$$n+\sqrt n-f(n)=z(n)-1+(\sqrt n-q).$$

Hence for an integer $K\ge1$, the saving is at least $K$ exactly when
$z(n)\ge K+1$. Each maximal run of such indices that starts and ends
inside the block enters via a stationary step and exits via a double.
If $q,q+1$ are prime powers, $z(a+1)=0$ and $z(b)=-1$, so **every** run
has both crossings. Put $k=K+1$. A qualifying index must satisfy
$a+1+k\le n\le b-k-1$: reaching height $k$ costs $k$ steps from $a+1$,
and dropping to $-1$ costs $k+1$ steps. In particular the count is at
most $\max(0,b-a-2k-1)$, and at most $\min(Z,D)$ runs are possible.
Conversely if $z$ reaches height $M\ge k$, the unit-step bound ensures at
least $2(M-k)+1$ qualifying indices around that point. This counts
**net** stationary steps, not all stationary steps; many cancelling
stationary/double pairs need not make a deep run. The consecutive
prime-power assumption here is local; it does not assert there are
infinitely many such pairs.

In fact all three steps from $q^2-2$ to $q^2+1$ are unit steps for every
prime power $q\ge3$: Parsons gives the middle and rightmost square
anchors, Wu et al. give $q^2-2$, and Parsons 1976 (even $q$) or Zhang et
al. (odd $q\ge5$) give $q^2-1$; for $q=3$ use $f(8)=12$.
Across $q^2-q$ for even $q\ge4$, both adjacent values have excess $q+1$.
The two steps are $(1,1)$ if the middle excess is $q+1$ and $(0,2)$
if it is $q$; these bounds do not decide the middle value in general.

## A square block with no saving, for every power of two

[Boza, Theorem 6](https://arxiv.org/html/2409.12770v2#Thmtheorem6) says
$b\le h(a)$ or $h(a+b)\le b$ for positive $a,b$. In particular, if
$h(n+q)\ge q+1$ then $h(n)\ge q$. For $q=2^j\ge4$, the even family
and the two square anchors give $h(m)=q+1$ throughout
$[q^2-q+1,q^2+1]$. Shifting this band down by $q$ gives $h(n)\ge q$
throughout $[(q-1)^2,q^2-q+1]$. Combining the bands yields

$$ f(n)\ge n+\lceil\sqrt n\rceil\qquad ((q-1)^2\le n\le q^2,\ q=2^j\ge2). $$

The $q=2$ block follows from the small table. These square blocks contain
no witnesses for any $c>0$. For $q\ge4$, Parsons' upper bound gives
$h((q-1)^2)=q$ and keeps $h$ in $\{q,q+1\}$ throughout the block. Thus the non-unit steps
alternate double, stationary, double, and so on, ending with a double
($D=Z+1$). This does not require $q-1$ to be a prime power.

Shifting again, now by $q-1$, gives $h(n)\ge q-1$ for
$(q-1)(q-2)\le n\le (q-1)^2$ when $q\ge4$, so even this adjacent
interval has no positive saving. For odd prime powers the high anchor
bands are shorter, so the first shift does not generally cover a full block.

### Where the shift stops for odd prime powers

For odd prime powers $q\ge7$, put $T=2\lceil q/4\rceil$. The high
anchors give $h=q+1$ on $[q^2-T,q^2+1]$ except possibly at $q^2-T+1$.
The increment bound gives $h\ge q$ at that hole and one step before the
band. Boza with $b=q$ shifts the high anchors to a lower bound $h\ge q$
on $[q^2-q-T,q^2-q+1]\setminus\{q^2-q-T+1\}$. The odd exact family
already supplies $h=q$ at the left end of this shifted band; the DS1
bounds add $q^2-q+2$. In particular there is no positive saving on
these covered sets, but the first nonsquare index $v=(q-1)^2+1$
precedes the shifted band since $q-T-2>0$.

At the omitted shifted index $n=q^2-q-T+1$, the next index has
$h(n+1)\ge q$, so $h(n)\ge q-1$. Since $n\le q^2-q<(q-1/2)^2$,
the saving there is strictly less than $1/2$. More generally this bound
holds whenever $n\le q^2-q$ and either $n+q$ or $n+q+1$ is a high
anchor. It does not extend to the uncovered left gap.

The local inputs cannot fill that left gap. On $[(q-1)^2,q^2+1]$ set
$h=q$ by default, set $h=q+1$ at the high anchors, and set $h(v)=q-1$.
This satisfies the odd anchor families and the two DS1 bounds there,
Parsons' upper bound, and the one-Lipschitz step condition. For Boza
with both arguments $a,a+b$ in the block, $b<q$ satisfies the first
alternative, $b>q$ satisfies the second, and $b=q$ needs checking only
at $a=v$. There $v+q=q^2-q+2<q^2-T$ and $h(v+q)=q$. Thus even all
such local Boza constraints allow a positive saving at $v$. This is not
a countermodel to additional exact values (such as the finite table),
constraints outside this block, or Ramsey graph structure.

### Fixed offsets above prime-power squares

For a prime power $q$ and $t\ge1$, monotonicity and the anchor at
$q^2+1$ give $f(q^2+t)\ge q^2+q+2$. Using
$\sqrt{q^2+t}-q\le t/(2q)$, the saving is at most
$t-2+t/(2q)$. Thus fixed or bounded offsets above these squares
cannot yield growing savings. At $t=2$ the bound tends to zero.

### Polarity deletions at the two target scales

For a fixed order $N=n+d$, a $C_4$-free graph with minimum degree at
least $d$ is a counterexample at that order: its complement has maximum
degree at most $N-1-d=n-1$, so $f(n)>N$. An upper bound $f(n)\le N$
requires ruling out **every** such graph, not just failing to construct
one by polarity deletions.

For odd prime-power $q$, remove the $q+1$ absolute points of the
orthogonal polarity of $\mathrm{PG}(2,q)$. In coordinates the absolute
points are the conic $xz=y^2$ for the form
$xz'+zx'-2yy'$. Restricting a polar line to the parametrization
$[u^2:uv:v^2]$ gives a nonzero homogeneous quadratic, so a surviving
vertex loses at most two neighbors. The remaining $q^2$ vertices have
minimum degree at least $q-1$. Thus $f(q^2-q+1)\ge q^2+1$,
recovering the DS1 lower endpoint constructively. The same conclusion
for even $q$ follows from the exact family above. These are lower,
not upper, bounds and exclude positive saving at that argument.

An order-$q$ projective polarity graph has only $q^2+q+1$ vertices, so
at $n=q^2+q$ its subgraphs can only obstruct $d\le1$. In contrast,
if $r=q+1$ is a prime power, the square anchor at $r^2$ and Boza with
$b=r$ give $h(q^2+q)=h(r^2-r)\ge r$, excluding positive saving also
at this argument. For $r$ a power of two there is a direct construction:
use the affine graph over $\mathbb F_r$ with $y+y'=xx'$ and remove one
vertex in the column $x=0$. Vertices in that column have degree $r-1$
and no edges to each other; all other vertices start with degree $r$
and lose at most one neighbor. Distinct vertices have at most one
common neighbor by subtracting the two defining equations. This gives
$r^2-1=(q^2+q)+q$ vertices of minimum degree at least $q$, as needed.
Without the prime-power assumption on $q+1$, these arguments do not
give the same bound near $q^2+q$.

## SAT checks for the first unresolved values

[search_graph.py](search_graph.py) uses `python-sat` to test whether a
$C_4$-free graph on $N$ vertices can have minimum degree $d=N-n$.
Every satisfying assignment is checked again as a graph. The
unrestricted encoding forbids the three four-cycles on each four-set
and constrains vertex degrees. From any vertex $v$, the nonbacktracking
two-step walks end at distinct vertices other than $v$, so
$\deg(v)(d-1)\le N-1$. If $N<d(d+1)+1$ and $d>0$, the same count
rules out minimum degree $d+1$. A degree-$d$ vertex can then be labeled 0. Its
neighbors induce a matching. When that matching has $m$ edges, the
neighbors must use at least $d(d-1)-2m$ distinct vertices outside the
closed neighborhood of 0; relabeling these disjoint groups gives the
symmetry breaking in the search. The unrestricted encoding agreed
with direct graph enumeration at every degree threshold on 2–6 vertices.

| $n$ | Test order $N$ | Result |
| --- | --- | --- |
| 39 | 46 | In our unrestricted SAT run, root matching size 2 was UNSAT and size 3 timed out. The spectral check below closes both cases. |
| 39, 42, 44, 46 | 46, 49, 51, 53 respectively | No induced subgraph of the order-7 projective polarity graph has the required minimum degree 7. |

The restricted answers were cross-checked by closing deletion sets
under two rules: a deleted point forces any adjacent absolute point
to be deleted, and a deleted pair forces its unique common polar
point to be deleted (if this is one of the pair it is already deleted).
A surviving absolute point cannot lose a neighbor, and a surviving
nonabsolute point cannot lose two. The closure enumeration up to
size 11 gave sizes 0, 1, 3, and 5 only, excluding the required deletion
counts 11, 8, 6, and 4. The six order-49, 174-edge $C_4$-free graphs in
the [Afzaly–McKay data](https://users.cecs.anu.edu.au/~bdm/data/extremal.html)
all have minimum degree 6 and do not witness $f(42)>49$ either.
No Ramsey upper bound follows from these restricted failures or the timeout.

To reproduce the SAT checks, install `python-sat` (tested with
`1.9.dev25`) and run, for example:

```sh
python3 programs/erdos552/search_graph.py 39 46 --seconds 120
python3 programs/erdos552/search_graph.py 42 49 --polarity 7
```

### Exact spectral checks at 39 and 51

See [the spectral criterion and scan](SPECTRAL.md) for the general
regularity gate and why it does not reach strict-saving orders.

The subsequent [public, not yet peer-reviewed spectral proof](https://github.com/zach7036/c4-star-ramsey/tree/86a1c5055eea5e3891b2eeaea6c7ee1b3977bd33)
gives $f(39)=46$, $f(51)=59$, and $f(83)\le93$. We checked the numerical
certificates independently with [check_spectral.py](check_spectral.py),
using only integer and rational arithmetic. The lower bounds at 39
and 51 also have explicit graph witnesses and were checked directly.

At order 46, minimum degree 7 forces 7-regularity. The root has two or
three incident triangles. Two would leave no vertices outside the
distance-two ball. In the distance-two cell of a matched neighbor,
each of the five vertices would have to meet one vertex in every
cell except the partner cell, hence exactly one within its own cell.
This would give a perfect matching on five vertices. Thus every vertex
has three incident triangles, and the edges in no triangle form a
perfect matching. Writing $B$ for the cubic graph of pairs with no
common neighbor gives $A^2=6I+J-B$, so the nonprincipal adjacency
eigenvalues lie in $[-3,-\sqrt3]\cup[\sqrt3,3]$. The degree-five
moment is $2\kappa-615$, where $0\le\kappa\le46$ counts vertices whose
two distance-at-least-three vertices are adjacent. The check bounds
the positive eigenvalue count between $4234009/200000$ and
$4361769/200000$ using the cited dual polynomials and exact Bernstein
coefficients on rational subintervals. There is no integer in this
interval. This avoids rerunning the larger SAT cases. A [separate
public LRAT computation](https://github.com/suitedaces/ramsey-c4-star39/tree/d20470914e9f496e4b4fd47c4bcc38f6f832da6b)
also reports $f(39)=46$; we did not replay its proofs.

At orders 59 and 93 the same degree count forces regularity of degree
8 and 10 respectively. The deficiency graph $B$ is then a union of
cycles. For every irrational cycle eigenvalue $\mu=2\cos(2\pi a/d)$,
the check computes the field norm of $k-1-\mu$ at $k=8,10$ by factoring
the recurrence $V_0=2$, $V_1=x$, $V_d=xV_{d-1}-V_{d-2}$ at $x=k-1$
over the divisor orders of $d$. The nonsquare norm forces the two
signs of $\sqrt{k-1-\mu}$ to contribute equally to the trace. The
rational $\mu$ can give only $\pm3$ or equal sign pairs, so the trace
off the all-ones direction must be divisible by 3, not $-8$ or $-10$.
This proves the upper bounds; the order-93 bound does not decide $f(83)$.

## The order-92 obstruction at 83

The remaining question for $f(83)$ is whether a $C_4$-free graph $G$
on 92 vertices has minimum degree at least 9. A witness gives $f(83)=93$;
nonexistence gives $f(83)=92$, the first positive saving.

The [local LP and two-edge moment tests](RELAXATIONS.md) do not
exclude the order-92 witness or any of 31 strict-saving targets
through star index 150 that survive the lower-envelope test.
At order 92 a stronger finite flag SDP, with vanishing four-cycle
moments and exact two-root PSD constraints, is also feasible.

**Degree constraints.** Distinct nonbacktracking two-step walks from
$v$ have distinct endpoints. Thus $8d(v)\le91$ and $d(v)\in\{9,10,11\}$.
Write $x,y,z$ for the counts of these degrees. Theorem 1 of
[Wu–Sun–Zhang–Radziszowski](https://www.cs.rit.edu/~spr/PUBL/cws14.pdf)
gives $e(G)\le459$, so $414\le e(G)\le459$ and $x\ge z+2$. The pair
count $\sum_v\binom{d(v)}2\le\binom{92}2$ gives $9y+19z\le874$,
which is weaker here than the edge bound. If $m_v$ is the size of the
matching induced by $N(v)$, the count of the radius-two ball gives

$$9d(v)+\sum_{u\sim v}(d(u)-9)-2m_v\le91.$$

In particular a degree-11 vertex lies in four or five triangles, and
at least nine of its neighbors have degree 9. Neither the edge bound
nor this local bound excludes a 9-regular witness.

**Extremal data.** Attaching a new vertex to an absolute point of the
orthogonal polarity of $\mathrm{PG}(2,9)$ and one of its neighbors gives
452 edges: the chosen pair has no common neighbor in the simple
polarity graph, since its unique common neighbor before removing loops
was the absolute point. Thus $452\le\operatorname{ex}(92,C_4)\le459$;
the minimum-degree threshold of 414 edges is below this interval.
[Füredi's theorem as surveyed by Ma–Yang](https://arxiv.org/abs/2107.11601)
applies at $q^2+q+1$ for $q\ge14$, not at $(q,N)=(9,92)$.
[Firke–Kosek–Nash–Williford](https://arxiv.org/abs/1201.4912) concern
$q^2+q$ for even $q$, and the $C_4$ section of the
[Afzaly–McKay tables](https://users.cecs.anu.edu.au/~bdm/data/extremal.html)
ends at order 49. Girth-five tables also forbid triangles and do not
give an upper bound for this problem.

**An edit lower bound for every polarity.** Start from the simple
polarity graph of any plane of order $q$, and try to add a vertex $w$,
deleting old edges and adding $t$ old–old edges. If the resulting graph
is $C_4$-free with minimum degree at least $q$, put $S=N(w)$ and $s=|S|$.
For an old vertex $v$, let $a_v$ be its number of added old neighbors,
$k_v$ the number of its original polar neighbors in $S$ counting its
loop, $\ell_v$ the indicator that this loop is counted, and $r_v$ the
number of deleted old neighbors of $v$ in $S$. At most one original
neighbor in $S$ can survive at each $v$, so $k_v\le1+r_v+\ell_v$.
The minimum degree bounds all deletions at $v$ by
$1+a_v+\mathbf1_{v\in S}-\mathbf1_{v\text{ absolute}}$, so $k_v\le3+a_v$.
Consequently

$$\binom{k_v}2\le\tfrac32(r_v+\ell_v)+\tfrac12a_v(a_v+2).$$

Every pair of $S$ has exactly one original polar common neighbor when
loops are included. Also $\sum_v(r_v+\ell_v)\le 2s+2t$, by counting
deleted incidences at $S$, with the loops canceling the initial degree
deficit at absolute points. Finally $\sum_v a_v=2t$ and
$\sum_v\binom{a_v}2\le\binom{t}2$, since different added edges share at
most one endpoint. Summation yields

$$s(s-7)\le t(t+11).$$

As $s\ge q$, deletion-only extensions are impossible for $q\ge8$;
at $q=9$ at least two old–old edges must be added. For $q\ge9$ the bound
also implies $t\ge q-8$, since $(q-9)(q+2)=q(q-7)-18$.

**Restricted repair search.** [search_extension.py](search_extension.py)
finds a polarity by extending a partial point-to-line duality using
joins and meets. It checks the resulting graph and then uses SAT to
extend the induced graph on the retained vertices, allowing all edges
incident to the replacement vertices to be changed. It tests both
classical polarities (10 and 28 absolute points) and examples of both
[Hughes types](https://doi.org/10.1017/S1446788700011277) (16 and 22).
The [Moorhouse incidence data](https://jaanos.github.io/tables/moorhouse/pub/planes/)
are formatted as one incidence-set row per line or point. Hall and
dual Hall are not self-dual, so neither admits a polarity. This does
not rule out constructions combining the two planes or using their
incidence graphs in another way. For example, using Moorhouse's
`pg29.txt` and `python-sat` as above:

```sh
python3 programs/erdos552/search_extension.py pg29.txt \
  --absolutes 10 --remove 4 4 8 8 12 12 16 16 20 20 \
  --attempts 240 --seconds 180 --seed 552
```

An UNSAT answer excludes only the specified retained core, not all
order-92 graphs. The wedge encoding was cross-checked against direct
enumeration of all induced cores and degree thresholds on 1–5 vertices.

**Unrestricted cube-and-conquer.** [search_cubes.py](search_cubes.py)
uses the degree-9 root and private-neighbour labels of the earlier
SAT encoding. Such a root exists: $92\cdot10/2=460$ exceeds the
459-edge cap. The script covers matching sizes 0 through 4 and
forbids repeated wedges with the same endpoints instead of listing
four-cycles. It probes both signs of sampled edge variables with unit
propagation, drops contradictory branches, and submits the remaining
cubes to CaDiCaL workers. A conflict budget exhaustion leaves the cube
open; all cubes must be excluded to obtain unrestricted UNSAT.

```sh
python3 programs/erdos552/search_cubes.py --self-test
python3 programs/erdos552/search_cubes.py --jobs 12 --depth 3 \
  --conflicts 100000 --passes 0
```

The parallel driver uses POSIX fork and reuses each worker's solvers.
Passes double the conflict budget for unresolved cubes.
Use `--split-after K` to refine open cubes after pass `K`, or
`--resume-root-log FILE --split-after 0` to refine on resuming an
unrefined run with identical initial cubing options. Resume skips
only logged UNSAT roots, not budget-exhausted roots. The driver
checks SAT witnesses directly but does not export independently
checkable UNSAT proof logs.

**General offset.** At order $N=q^2+q+2$ and degree $q$, the star
argument is $n=q^2+2$. For prime powers $q$, Parsons and monotonicity
give $f(n)\ge N$, and the absence of a witness at $N$ would give equality.
The saving in that case is
$\sqrt{q^2+2}-q=2/(\sqrt{q^2+2}+q)<1/q$. A witness instead rules out
positive saving at that index. Thus even nonexistence at infinitely
many of these orders could not establish #552(ii).

## A limitation that survives Boza's pruning inequality

Boza's extra graph-derived constraint still cannot force a single
saving from the cited input data.
Indeed the baseline $u(n)=\lceil\sqrt n\rceil$ satisfies the constraint:
if $b>u(a)=s$, then $a\le s^2$ and $a+b\le(b-1)^2+b\le b^2$.
The constraint is closed under pointwise maximum: if neither sequence
reaches $b$ at $a$, neither exceeds $b$ at $a+b$. So the model
$\widetilde h=\max(h,u)$ obeys Boza's inequality. Taking a maximum also
preserves the adjacent one-Lipschitz bound on excess, all exact anchors
at or above $u$, and all pointwise upper bounds at or above $u$ (including
Parsons' and Boza's). But $n+\widetilde h(n)$ never has a positive saving.
This is a countermodel to an implication from those inputs, not a
claim about which sequence comes from graphs or a disproof of #552(ii).

[JumpCounting.lean](JumpCounting.lean) checks the implication from the
high anchor band, the two local saving bounds, maximum closure, the
square-root baseline, and superlevel localization for integer walks. To reproduce:
`python3 programs/erdos552/check_values.py`; evaluate the Lean file with
`lake env lean -DwarningAsError=true /absolute/path/to/JumpCounting.lean`
from the Left to Solve pinned Formal Conjectures checkout (Lean 4.33.1).
