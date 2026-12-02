# Spectral tests and the saving threshold

The [public spectral proofs](https://github.com/zach7036/c4-star-ramsey/tree/86a1c5055eea5e3891b2eeaea6c7ee1b3977bd33)
exclude $(N,d)=(46,7),(59,8),(93,10)$ for a $C_4$-free graph
of minimum degree at least $d$. Here is the common reduction,
with its range of applicability.

## The regularity gate

For every vertex $v$ the neighbours reached by distinct
nonbacktracking two-step walks are distinct. Hence
$d(v)(d-1)\le N-1$. Put $r=N-1-d(d-1)$; $r<0$ is
impossible, and $0\le r<d-1$ forces $d$-regularity.

Let $A$ be the adjacency matrix, $J$ the all-ones matrix, $D$
the diagonal of actual degrees, and $B$ the adjacency matrix
of distinct pairs without a common neighbour. In general
$A^2=J+D-I-B$. In the regular case,

$$ A^2=J+(d-1)I-B,\qquad B\mathbf 1=r\mathbf 1. $$

$A$ and $B$ commute and preserve $\mathbf 1^\perp$. On that
space each eigenvalue $\mu$ of $B$ corresponds to squared
eigenvalue $d-1-\mu$ of $A$, with the sign to be determined.
The required trace of $A$ on $\mathbf 1^\perp$ is $-d$.

**Trace criterion.** For a rational $\mu$, the corresponding
rational invariant subspace contributes an integer multiple
of $\sqrt{d-1-\mu}$ if that root is integral; the coefficient
is bounded by the dimension and has the same parity.
A nonsquare radicand instead forces equal sign multiplicities
and zero trace (an odd dimension is impossible). When $\mu$
is irrational, apply the same sign-balance argument over
$\mathbb Q(\mu)$: a nonsquare field norm of $d-1-\mu$ suffices
to show it is not a square in that field. In that case the
quadratic conjugation fixes $\mu$ and interchanges the two
signs, so they cancel. A square norm need not give a square
radicand; the implemented test leaves such a case unresolved.

* At $r=0$, the only radicand is $d-1$; the trace is impossible
  for $d\ge3$, since a nontrivial integral square root of $d-1$
  cannot divide $d$.
* At $r=1$, $B$ is a matching. Its $\mu=1,-1$ subspaces on
  $\mathbf 1^\perp$ have dimensions $N/2-1,N/2$. The integer
  trace test includes the signed multiplicity constraints.
* At $r=2$, $B$ is a disjoint union of cycles. For each
  possible primitive cycle order $m$ it suffices to consider
  $\mu=2\cos(2\pi/m)$ and its conjugates. With $x=d-1$, set
  $V_0=2$, $V_1=x$, $V_j=xV_{j-1}-V_{j-2}$. Then $V_j-2$
  factors as the product of $x-\mu$ over all $j$th roots of
  unity, including multiplicities. The factors at $\pm2$
  occur once when present; primitive orders $m\ge3$ contribute
  the square of the corresponding field norm. This computes
  norms by exact division over divisors. If all irrational
  primitive orders through $N$ force sign balance, the trace
  is impossible when $d$ is not divisible by the gcd of the
  available integral square roots for $\mu\in\{-2,-1,0,1,2\}$.
  The gcd test does not assert that a compatible cycle
  partition exists. It recovers the exclusions at 59 and 93.

**Bernstein criterion.** For $r<d-1$, the spectrum on
$\mathbf 1^\perp$ is supported in two separated intervals
with endpoint magnitudes $\sqrt{d-1-r}$ and $\sqrt{d-1+r}$,
using the norm bound $\|B\|\le r$. Polynomial majorants and
minorants for the indicator of the positive interval,
certified by Bernstein coefficients on subintervals, bound
the integer positive-eigenvalue count via the spectral moments.
The first five moments, starting with exponent zero, are
$N-1,-d,Nd-d^2,6T-d^3,Nd(2d-1)-d^4$, where $T$ is the
number of triangles. The fourth-power trace follows by summing
the squares of the entries of $A^2$: the diagonal entries are
$d$ and the off-diagonal entries are 0 or 1. At order 46
the local triangle argument fixes $T$ and bounds the
fifth-power moment; the resulting interval for the count
lies strictly between 21 and 22. The checker reuses that
specific certificate, not an assumed supply of such
polynomials and moment bounds for all cubic $B$.

## Scan of strict-saving targets

For nonsquare $n$, the largest integer below $n+\sqrt n$ is
$n+\lfloor\sqrt n\rfloor$, without subtracting one. Thus the
requested floor-minus-one target uses $N=91$ at $n=83$, whereas
the largest strict-saving target uses $N=92$. The scan tests
both, with $d=N-n$ in each case.

| Target | $n$ | $N$ | $d$ | $r$ | Degree cap |
| --- | ---: | ---: | ---: | ---: | ---: |
| Floor minus one | 83 | 91 | 8 | 34 | 12 |
| Largest strict | 83 | 92 | 9 | 19 | 11 |
| Floor minus one | 7968 | 8056 | 88 | 399 | 92 |
| Largest strict | 7968 | 8057 | 89 | 224 | 91 |

Neither scan certifies a saving at **any** $1\le n\le10{,}000$.
The degree is below two at 8 and 4 indices respectively;
all other indices fail the regularity gate. In particular the
93-vertex trace calculation cannot rule out a 92-vertex witness.
The lower envelope already exceeds the proposed target at
5,312 and 2,962 indices, respectively, so those targets cannot
give valid Ramsey upper bounds there regardless of the method.

## Why the gate cannot give an infinite family

Writing $N=n+d$ gives $r=n-(d-1)^2$. To certify even a strict
positive saving needs $d<\sqrt n$, so for integral $d\ge1$
one has $r\ge2d$. This is already beyond both the forced
regularity gate and the two-band separation furnished by
$\|B\|\le r$, even if regularity is imposed by hand. More
precisely, if the certified saving is $c'=\sqrt n-d$, then
$r=(c'+1)(2d+c'-1)$, linear in $d$ even for fixed $c'$.
For degree excesses $x_v=d(v)-d$, pair counting gives only
$\sum_v x_v(2d-1+x_v)\le Nr$; with this slack it does not
make the degree perturbation low rank.

A possible starting identity without regularity uses
$u=\mathbf 1/\sqrt N$, $P=I-uu^T$, $C=PAP$, and $g=PAu$:

$$ C^2=P(D-I-B)P-gg^T,\qquad
\operatorname{tr}(C)=-u^TAu. $$

Compression removes $J$, but introduces the rank-one
correction and retains the varying diagonal. The matrix
$B$ need not commute with $A$, so cycle-order norms cannot
be applied to it as though each of its eigenspaces were
invariant under $A$. New degree or spectral structure would
be needed even for $c'>0$. [SpectralBudget.lean](SpectralBudget.lean)
checks the algebraic compression identity and the saving
defect inequality, not a new Ramsey bound.

    python3 programs/erdos552/check_spectral.py
    python3 programs/erdos552/scan_spectral.py
