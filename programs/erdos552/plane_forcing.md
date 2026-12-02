# Late windows: one-plane forcing fails; two-plane forcing is open

Put $N=q^2+q+1+s$ and take $s=1,2$. The proposed implication
is that a $C_4$-free graph on $N$ vertices with minimum
degree at least $q-1$ forces a projective plane of at least
one of the orders $q+1,\ldots,q+T$. It asks for existence
of a plane, not an embedding.

## Small tests

The checker reconstructs the exact $\mu$ table through 49
from [Boza, §3](https://arxiv.org/html/2409.12770v2#S3)
through order 44 and the proofs cited in
[degree_six.md](degree_six.md) for 45–49. It cross-checks
the stored census and exact windows. Specifically, the
first $n$ with $R(C_4,K_{1,n})>N$ gives $\mu(N)=N-n$.

| $q$ | Orders for $s=0,1,2$ | Exact $\mu$ | Plane at $q+1$? | Plane at $q+2$? |
|---:|---|---|---|---|
| 2 | 7, 8, 9 | 2, 2, 2 | Yes | Yes |
| 3 | 13, 14, 15 | 3, 3, 4 | Yes | Yes |
| 4 | 21, 22, 23 | 4, 4, 4 | Yes | No |
| 5 | 31, 32, 33 | 5, 5, 5 | **No** | Yes |
| 6 | 43, 44, 45 | 6, 6, 6 | Yes | Yes |

The $q=5$ certificates disprove **$T=1$ for both offsets**:
order 6 is ruled out by Bruck–Ryser. At $q=9$, the stored
11-field deletion witnesses give minimum degree 8 at
92 and 93, refuting $T=1$ again by
[Lam–Thiel–Swiercz](https://doi.org/10.4153/cjm-1989-049-4)
at plane order 10. Both examples have planes at $q+2$,
so neither refutes $T=2$ or any eventual version of $T=1$.
No $q$ in these small checks has both orders excluded.

At $q=10$ the checked lower bounds for $N=111,112,113$
are 9, 9, 10, and at $q=12$ those for $N=157,158,159$
are 11, 11, 12. These already answer the existence test
at $q-1$. The planes of orders 11 and 13 exist, so none
of these orders tests a gap; nonexistence at order 10
and the open order 12 concern $q$, not $q+1$.

For the two unknown steps up from these lower bounds,
a small Kissat pilot at $(N,\delta)=(112,10),(158,12)$
tested rooted profiles 0, 928, 2642 and 0, 2410, 6575,
respectively. The root degree was the target minimum.
Branch capacity left 2248 of 2643 and 5202 of 6576
profiles for those root degrees, respectively. All six
selected profiles were UNKNOWN at 15 seconds each.
No exact value at 112 or 158 follows from the pilot.

## Genuine gaps and tested construction families

To exclude both $q+1$ and $q+2$ by Bruck–Ryser, one needs
$q\equiv0\pmod4$. Then the same test cannot exclude $q$.
In fact **no triple of consecutive orders** can all be
excluded by Bruck–Ryser. Ruling out the two next plane
orders does not itself ban constructions from other
orders, nor is a graph witness required to come from a
plane. At $q=20$, Bruck–Ryser excludes both 21 and 22;
the two targets are 422 and 423 at minimum degree 19.
The next gaps certified by that test through 150 are
$q=68,76,92,132,140$.

- **Sum graphs.** The existing template-transfer and
  annealing search covered 62 abelian host/group jobs
  for these six parameters, at host orders from
  $q^2+q+2$ through $q^2+q+6$. It found no certificate.
  This is not an exhaustive search of Sidon sets.
  At the even target $N=q^2+q+2\equiv2\pmod4$ there
  is a rigorous restriction: a sum graph from a
  $(q-1)$-mark Sidon set must be loopless to have degree
  $q-1$, so all marks must be in the single nonzero
  coset of $2A$ in the abelian group $A$. Then the
  $(q-1)(q-2)$ ordered differences must fit in
  $|2A|-1=(q^2+q)/2$ nonzero elements, impossible
  for $q\ge8$. This does not exclude $q$ marks.
- **Circulant lifts at 422.** A simple base of order
  2 cannot achieve degree 19. A circulant base of
  order 211 with degree at least 19 has two steps
  $a,b$ with $a\ne\pm b$. A two-lift that avoids
  four-cycles must give odd voltage sum to each
  parallelogram $(x,x+a,x+a+b,x+b)$. Summed over all
  211 translates, each edge contribution appears
  twice, but the right hand side is odd. Thus no such
  two-lift works, even with arbitrary two-point
  permutations on the base edges.
- **Circulant lifts at 423.** Bases of orders 3 and 9
  have insufficient degree. For an odd circulant base
  of order $b$ with inverse-closed step set $S$, the
  codegree for difference $d\ne0$ is odd exactly for
  $d\in2S$: represent $d=u-v$ and pair $(u,v)$ with
  $(-v,-u)$, leaving only fixed pairs $u=-v$. If the
  number $f$ of sheets is odd, the necessary codegree
  cap $f$ gives
  $|S|(|S|-1)\le(f-1)(b-1)+|S|$.
  The cap follows because from one lifted point each
  base two-step path reaches one of only $f$ points over
  its other endpoint, all of which must be distinct.
  For $(b,f)=(141,3)$ the inequality excludes degree
  20 and above, and for $(47,9)$ it excludes 22 and
  above. Since the degree is even, only degree 20 on
  47 vertices remains. Exact step-set enumeration
  found zero of 1,144,066 with codegree at most nine.
  This excludes all circulant simple-base lifts at 423,
  including permutation lifts. Noncirculant and
  multigraph bases have not been excluded.

## A deletion bound and the remaining gap

For **any** order-$r$ plane admitting a polarity, let $B$
be its symmetric incidence matrix with absolute-point loops
retained, and put $V=r^2+r+1$. Then $B^2=rI+J$ and
$B\mathbf1=(r+1)\mathbf1$. For the indicator of $N$
retained points, write $\mathbf1_S=(N/V)\mathbf1+z$.
Since $\|z\|^2=N(1-N/V)$ and $B$ acts with spectral norm
$\sqrt r$ on $\mathbf1^\perp$, the average degree of
any graph using only those surviving polarity edges is
at most

$$
 (r+1)\frac NV+\sqrt r\left(1-\frac NV\right).
$$

For fixed $t\ge3$ and $r=q+t$ this is
$q+1-t+O_t(q^{-1/2})<q-1$ for sufficiently large $q$.
In particular, deleting from a slightly larger polarity
graph does not extend the known constructions
past a two-order gap asymptotically. The bound already
excludes $r=q+3$ at $q=68,76,92$, but not at $q=20$.
It says nothing about rewiring or arbitrary graphs.

For arbitrary graphs the pair-counting slack at minimum
degree $q-1$ is $4q+s-2$ per vertex. Even if the graph is
$(q-1)$-regular, its adjacency matrix satisfies
$A^2=(q-2)I+J-D$ with a defect matrix $D$ of that row
sum, rather than a projective-plane identity. At $s=2$
on these gaps $(q-1)$-regularity is impossible by parity,
but irregular graphs are still allowed. There is no
argument removing the defect term or producing a plane
by any other construction. Neither a theorem for $T=2$
nor a counterexample is established. Proving $T=2$ even
just on $q=740+1764j$ and for one of $s=1,2$ would suffice
for the $c=1/2$ endpoint; no new deficit-two order is proved.

Run **python3 -B verify_plane_forcing.py** for the small
table, certificates, finite deletion estimates and
circulant count. To rerun the Sidon pilot, pipe
`verify_plane_forcing.py --sidon-jobs` into the compiled
`sidon_search.cpp`, then check its output with
`verify_plane_forcing.py --sidon-result PATH`.
