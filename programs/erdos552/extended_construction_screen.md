# Deficit-two construction screen through 3000

The screen incorporates the [Parsons, Zhang–Chen–Cheng and
Monte Carmelo families](construction_screen.md) and the
[retained certificates through 183](deficit_two_screen.md).
At $q^2+q+1$ the Erdős–Rényi/Brown polarity graph supplies
the degree guarantee, not Füredi's edge upper bound. At
$q^2+q$ the [Firke–Kosek–Nash–Williford extremal
construction](https://arxiv.org/abs/1201.4912) deletes an
absolute vertex and gives the same minimum-degree bound $q$
already supplied by Parsons; the two-path bound forbids $q+1$
at that order.

The extension uses four further deletion bounds:

- **Absolute-point neighborhoods.** In an orthogonal polarity
  graph of order $q$, no edge at an absolute point $v$ lies in
  a triangle: the polar lines of adjacent $v,w$ meet at $v$.
  Delete $v$ and any subset of its $q$ neighbors. A surviving
  neighbor of $v$ loses only $v$, and any other survivor loses
  at most one neighbor by the codegree bound. Thus every order
  from $q^2$ through $q^2+q+1$ has minimum degree at least $q-1$.
- **Ovals and unitals.** For odd $q$ the absolute oval gives the
  same interval: each secant contains at most two absolute points,
  which are pairwise nonadjacent in the polarity graph. In even
  characteristic the absolute points are collinear; deleting that
  line and its pole leaves a $q$-regular graph on $q^2-1$ points.
  For a [unitary polarity](https://arxiv.org/abs/1710.09131)
  of plane order $q=s^2$, the $s^3+1$ absolute points are a
  unital and a nonabsolute polar line meets it in $s+1$ points.
  Full deletion gives order $M=q^2+q-s^3$ and degree $q-s$;
  every partial deletion also guarantees at least $q-s$.
  For $s\ge4$, $M\ge(q-s+2)^2$, so that lower bound cannot
  rule out deficit two. Further ordinary vertex deletions
  or the closed-neighborhood transform below cannot help:
  when $k\le\lfloor\sqrt N\rfloor-2$, the order drop $k+1$
  lowers $\lfloor\sqrt N\rfloor$ by at most one while the
  guarantee drops by one. The $s=2,3$ cases are included.
- **Affine radial lines.** In $\Gamma_q$, each vertex sees at
  most one neighbor on each line through zero, since adjacency
  on a line is a linear equation with right-hand side 1. The
  alternating form in characteristic two gives degree $q$
  (no loops), versus at least $q-1$ for the odd-characteristic
  form. Removing any $b$ whole radial lines and part of one more
  loses at most $b+1$ neighbors per vertex. Equivalently,
  deleting up to $t(q-1)$ points on $t$ lines loses at most $t$.
- **Closed neighborhoods.** The graph-order form of
  [Boza et al., Theorem 6](https://arxiv.org/html/2409.12770v2):
  from a witness $(M,k)$, obtain $(M-k-1,k-1)$ by deleting
  a vertex of degree $k$ and its neighbors. If necessary, first
  trim edges at one vertex to attain degree $k$ when all degrees
  are initially at least $k+1$. Every survivor loses at most
  one neighbor by the codegree bound. Iterate and also allow
  ordinary induced vertex deletions within each degree budget.

## What survives and why

Set $d=\lfloor\sqrt N\rfloor$. Only prime powers in $[d,d+5]$
can cover this block using the screened families. For $q<d$,
even the largest host $q^2+q+1$ is too small. Except for the
two small unitals, all seed orders are at least $q^2-q-2$.
To retain degree $d-1$, at most $q-d+1$ closed-neighborhood
deletions are allowed. Ordinary deletions cannot reduce the
order further than using all of that budget on closed
neighborhoods, so the smallest reachable order is at least

$$
q^2-q-2-\frac{(q-d+1)(q+d+2)}{2}.
$$

For $q\ge d+6$ this increases with $q$ and is already above
$d^2+2d$ at $q=d+6$. The radial-line bound separately starts at
$(d+1)(q-1)$ for odd $q>d$, and $d(q-1)$ for even $q>d$,
so it also cannot reach the block when $q\ge d+6$.

In the opposite direction: if $d$ is a prime power then
$0\le N-d^2\le d+1$ is covered; if $d+1$ is an odd prime power,
the radial-line bound covers $d\le N-d^2\le2d$; and if
$d+1$ is even and a prime power it covers the whole block.
Thus prime-power gaps create untouched blocks **for this
screen**: if consecutive prime powers are $p<q$, all blocks
$p<d<q-5$ survive beyond the finite exceptions. Such gaps are
arbitrarily long by prescribing two distinct prime divisors
for each member of a run via the Chinese remainder theorem.
In fact the screened-out orders have density zero: up to
$D^2$ at most $O(D/\log D)$ blocks can be covered at all, using
the prime number theorem and $O(\sqrt D\log D)$ higher prime
powers. Each block has $O(D)$ orders. This concerns specific
lower constructions, not the actual density of deficit two.
Nor does every survivor have to be far from a polarity order:
185 survives just two vertices above the order-183 polarity graph.

Run **python3 extended_construction_screen.py** for the list
up to 3000. After the [noncyclic and repaired sum graphs](above_polarity.md)
there were 1327 uncovered orders. The [Abelian Sidon screen](sidon_screen.md)
covers two more orders, leaving these 1325:

> 185–187, 190, 196–206, 208, 308–312, 314, 324–330, 332,
> 382–470, 472, 484–492, 494, 554–560, 562, 576–584, 586,
> 652–660, 662, 676–686, 688, 758–766, 768, 784–794, 796,
> 872–882, 884, 900–912, 914, 1058–1274, 1276, 1296–1310,
> 1312, 1408–1576, 1578, 1600–1616, 1618, 1724–1740, 1742,
> 1764–1782, 1784, 1894–2090, 2092, 2116–2136, 2138,
> 2258–2276, 2278, 2304–2324, 2326, 2452–2674, 2676,
> 2704–2726, 2728, 2864–3000.

These are candidates relative to the listed
constructions, not upper bounds on $\mu(N)$ or a classification
of all published witnesses.
