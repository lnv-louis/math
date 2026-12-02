# Lower-bound envelope for Erdős #552(ii)

Write $f(n)=R(C_4,K_{1,n})$ and $L(n)$ for the envelope of the inputs
below. The deficit $D(n)=n+\sqrt n-L(n)$ bounds the actual saving
from above. In particular, $D(n)>0$ does not exhibit a positive saving.

## A pencil deletion bound

For every prime power $q$ and $1\le n\le q^2$,

$$ f(n)\ge n+\left\lfloor\frac{n-1}{q-1}\right\rfloor. $$

Use an orthogonal polarity in $\mathrm{PG}(2,q)$ and an absolute point
$p$. The simple polarity graph has minimum degree $q$. Choose $k$
lines through $p$, including $p^\perp$. Their union has $kq+1$
points and contains their $k$ poles: each pole is on $p^\perp$.
Delete any $r$ points of the union including all $k$ poles. A surviving
vertex's polar line is not among the chosen lines, so it meets their
union in at most $k$ points. Thus the surviving graph has minimum
degree at least $q-k$.

For $q\le n<q^2$ take $k=\lceil(q^2-n)/(q-1)\rceil$, which lies in
$[1,q]$, and $r=q^2+1-n+k$. Then $k\le r\le kq+1$ and the surviving
order is $n+q-k$. This yields $f(n)\ge n+q-k+1$, the claimed formula.
For $n<q$ the formula only asserts $f(n)\ge n$; at $n=q^2$ use
Parsons' exact value $q^2+q+1$. Among powers $q$ with $q^2\ge n$, the
displayed integer bound is strongest at the smallest $q$.

Put $x=\sqrt n$ and take $q$ to be that next prime power. Then

$$ D(n)\le \frac{(q+1)(q-x)}{q-1}. $$

Indeed $(q-1)(L(n)-n+1)\ge n$ by the pencil bound, and
$(q+1)(q-x)-[(q-1)x-n+q-1]=(q-x)^2+1$. The bound is at most
$(1+2/(q-1))(q-p)$ on a block $p^2<n\le q^2$ of consecutive prime
powers. This is an upper estimate on $D$, not a lower bound on it.

If the next-prime gap from $x$ is $O(x^\theta)$, this gives
$D(n)\le O(n^{\theta/2})$. Using [Runbo Li's preprint, Theorem 3](https://arxiv.org/abs/2610.18923v2),
which states a left prime-interval exponent $0.52-\eta$ for some
$\eta>0$, gives the corresponding $O(n^{0.26-\eta/2})$.
A left interval at $x+2x^\theta$ lies to the right of $x$ for large
$x$ when $\theta<1$, so it suffices for this application.

### Prior work

**The exponent $21/80$ is already in print.** The [problem page](https://www.erdosproblems.com/552)
quotes $6n^{11/40}$ from [Burr–Erdős–Faudree–Rousseau–Schelp,
Theorem 2](https://www.renyi.hu/~p_erdos/1989-32.pdf). Their probabilistic
deletion argument is conditional on a consecutive prime-gap exponent.
[Chen–Zhang–Zhang (2025), p. 297, immediately after Theorem 2.7](https://ccj.pku.edu.cn/Article/DownLoad?id=679227200979013&type=ArticleFile)
explicitly give the $O(n^{21/80})$ upper/lower gap using
[Baker–Harman–Pintz](https://doi.org/10.1112/S0024611501013131).
The pencil gives a deterministic, local estimate, not a new asymptotic exponent.

**The integer pencil bound follows from prior constructions.**
[Gonçalves–Monte Carmelo–Nakaoka, Lemma 6.2 and Construction B](https://arxiv.org/abs/1710.06383)
give in their 2017 preprint, for $1\le d\le q$, a $d$-regular
subgraph on $d+1$ parts of size $q$ using only edges between parts.
For $d<q$ only finite classes are retained, so every
vertex has at most one neighbour in each other part. For $d=q$
there is also an infinity part; every finite vertex has at most
one neighbour in it, and it is independent. Set
$d=\lfloor(n-1)/(q-1)\rfloor$. When $q\le n<q^2$, delete
$q(d+1)-(n+d-1)$ vertices (between 2 and $q$) from one part,
choosing the infinity part when $d=q$.
The remaining $n+d-1$ vertices have minimum degree at least $d-1$,
yielding $f(n)\ge n+d$. This recovers the same bound, even though their
paper states multipartite Ramsey results rather than this formula.
The [#552 forum note](https://www.erdosproblems.com/forum/thread/552#post-1527)
concerns exact near-square cases; the Zhang–Broersma–Chen wheel transfer,
the Zhang–Chen–Cheng near-square work, and [Boza's preprint](https://arxiv.org/abs/2409.12770)
did not provide an earlier explicit statement of the all-$n$ pencil
formula in this audit. No novelty claim is needed for the formula.

## Finite inputs and census

[lower_envelope.py](lower_envelope.py) generates all 10,000 rows:

    python3 programs/erdos552/lower_envelope.py --limit 10000 > lower-envelope.csv

It combines the pencil bound, the $q^2-1$-vertex affine polarity
subgraph $\Gamma_q$ of minimum degree $q-1$ (the Zhang–Chen–Cheng
construction, giving $f(q^2-q)\ge q^2$), and the lower sides of the
near-square families in the [source table](README.md#infinite-families-near-squares).
It also uses the exact values in the ledger (including
[$f(101)=112$](STABILITY.md#the-first-two-minimum-degree-thresholds)), Boza's lower bound through
82, and the Noviani–Baskoro wheel lower bounds through star index 92.
The wheel in those bounds has one more vertex than the star's number
of leaves. Füredi-type extremal edge counts do not imply lower
bounds for minimum degree by themselves. Only deletions with a
minimum-degree guarantee enter $L$. This is the envelope of the audited
inputs, not a completeness claim over all published constructions.

The lower closure applies Chen's adjacent step bound in both
directions on the excess and Boza's implication from excess $\ge b+1$
at $j$ to excess $\ge b$ at $j-b>0$. Every such implication decreases
the certified height $h$ by at least one. The potential
$j-\binom h2$ never decreases along these implications. Parsons'
upper bound gives $h\le \sqrt j+2$; for $j\ge100$ this implies
$j-\binom h2\ge j/3$. Hence sources beyond $3\,\mathrm{limit}+100$
cannot affect a requested row by these implications.

Peak deficit by prime-power gap among $1\le n\le10{,}000$:

| Gap $q-p$ | $p,q$ at peak | $n$ | $n-p^2$ | $L(n)$ | $D(n)$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 16, 17 | 263 | 7 | 279 | 0.217275 |
| 2 | 17, 19 | 298 | 9 | 314 | 1.262677 |
| 3 | 64, 67 | 4131 | 35 | 4193 | 2.272856 |
| 4 | 19, 23 | 374 | 13 | 390 | 3.339080 |
| 5 | 32, 37 | 1044 | 20 | 1072 | 4.310989 |
| 6 | 83, 89 | 6952 | 63 | 7030 | 5.378654 |
| 8 | 89, 97 | 7968 | 47 | 8050 | 7.263654 |

The peaks grow with gap size in this range. They occur shortly
after the left prime-power square (offsets of order $p$ in this table),
not near the middle of the entire gap between squares. In particular
the largest peak is only 47 indices past $89^2$, in a block of length
1488. There are 7038 positive deficits, 4688 at least 1, 3021 at
least 2, and 1864 at least 3. The first positive deficit is still 83.

## What an upper bound would need

For every $c>0$, a proof of part (ii) must identify infinitely many
$n$ with $D(n)\ge c$ and prove an upper bound $f(n)\le n+\sqrt n-c$
there. The first condition alone cannot establish any saving. The
pencil estimate further requires $q-\sqrt n\ge c(q-1)/(q+1)$.

The unrefined Parsons upper bound is never tight throughout an
integer square block $[m^2,(m+1)^2]$: at $m^2+1$ his refinement removes
one. The CSV's selected upper bounds also include Boza's $m^2+3$
improvement, the Zhang–Chen–Cheng even-parameter parity bound, the
order-93 spectral bound, and the tabulated exact values. They meet the
lower envelope at every index of only the blocks $m=2,3,4,5$ among
$2\le m<100$; that is a statement about the inputs, not proof of
nontightness elsewhere. None of these upper bounds falls below
$n+\sqrt n$. In particular the symbolic refinements leave excess at
least $\lceil\sqrt n\rceil$; they do not supply a growing saving.

See [polarity stability](STABILITY.md) for the edge deficit required
by this route, a counterexample to same-order completion, and a
localized completion statement that would suffice for part (ii).

[JumpCounting.lean](JumpCounting.lean) checks the real-valued pencil
inequality conditional on its integer lower bound, and the implication
from infinitely many actual savings to infinitely many corresponding
deficit indices. The polarity construction and prime-gap inputs are
not formalized.
