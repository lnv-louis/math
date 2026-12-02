# An Abelian Sidon screen through order 3000

For an Abelian group $G$, take a set $A$ with distinct ordered
nonzero differences. Use vertex set $G$ and join distinct $x,y$
when $x+y\in A$. Two vertices have at most one common neighbor,
since it realizes their difference as a difference of marks.
The degree of $x$ is $|A|-\mathbf1[2x\in A]$. Thus for target
order $N$ and $d=\lfloor\sqrt N\rfloor$, either $d$ marks or
$d-1$ marks disjoint from $2G$ suffice at order $N$.

The input was all 1,327 [previously uncovered orders](extended_construction_screen.md)
through 3,000. For every such order and every Abelian group
of that order, enumerate the invariant factors by partitioning
the exponents in the primary decomposition. Include hosts
of orders $N+1,N+2,N+3$, with the degree target for $N$;
smaller hosts cannot reach $N$ by deletion. The 3,288 distinct
host/group/target jobs include 3,010 groups at the target orders.
For cyclic groups, try transformed Singer, Bose and Ruzsa
rulers over prime fields, greedily discarding conflicting
marks. Otherwise, or if this fails, use bounded simulated
annealing; a job may also stop by the ordered-difference count.
For a found host, attempt up to three vertex deletions, only
removing vertices with no surviving neighbor already at the
degree threshold. No nonabelian graphs were searched: the
sum condition uses commutativity for symmetry.

Two more orders are covered:

| Order | Host | Certificate |
|---:|---|---|
| 192 | $\mathbb Z_2\times\mathbb Z_{96}$ | 12 marks outside $2G$, giving a 12-regular graph |
| 194 | $\mathbb Z_{197}$ | 13 marks; deleting vertices 0, 6, and 50 retains minimum degree 12 |

The data are in **sidon_screen.tsv**. The other 1,325 orders
remain uncovered by the combined screen, starting at 185.
A supplementary run over orders 3,001–3,300 processed 715 jobs,
including 673 groups at the 300 target orders, and found no
additional certificate.
A bounded search miss is not a nonexistence result, even within
the Sidon construction class.

## Reproduce or verify

From this directory, run:

```sh
c++ -std=c++17 -O3 sidon_search.cpp -o /path/to/sidon-search
python3 sidon_screen.py jobs > /path/to/jobs
/path/to/sidon-search < /path/to/jobs > /path/to/results
python3 sidon_screen.py collect --result /path/to/results
python3 sidon_screen.py verify
```

The collector checks that every job has exactly one result.
The standalone verifier recomputes the distinct differences
and the final degrees from the small certificates, independent
of the search. A vertex label is a mixed-radix integer, with
the first listed cyclic factor as the least significant digit.

## What this can say about Erdős #552(ii)

Let $P(c)$ denote the fixed-$c$ Ramsey assertion. The
[deficit reduction](square_screen.md#arbitrary-graph-orders-and-the-endpoint)
gives

$$
\neg P(1/2)
\quad\Longleftrightarrow\quad
\mu(N)\ge\lfloor\sqrt N\rfloor-1
\quad\text{for every sufficiently large }N.
$$

So constructing these graphs at **all sufficiently large**
orders would disprove $P(1/2)$, and hence (ii). This is the
disproof direction, not an upper bound on $\mu$. At an
individual covered order, writing $d=\lfloor\sqrt N\rfloor$,
the largest forced star has at most $N-d$ leaves. Its saving
at that order is at most $\sqrt{N-d}-d<1/2$, since
$N\le d^2+2d$. Even coverage on a density-one set of orders
would not suffice: an infinite sparse set of deficit-two
orders would still give $P(1/2)$. A finite search that misses
some orders does not show that any of them has deficit two.

For an exact host order $N$, the ordered-difference bound is
$|A|(|A|-1)\le N-1$. In a cyclic group of odd order, doubling
is onto, so $|A|=d-1$ cannot suffice without changing the graph.
In even cyclic order, avoiding $2G$ forces all marks to be odd,
and all their differences are then even; this leaves at most
$N/2-1$ available differences. Thus for $d\ge8$ in cyclic
groups one needs at least $d$ marks. In a noncyclic group the no-loop option can
help, as at 184 and 192.

The classical [Singer, Bose–Chowla, and Ruzsa constructions](https://arxiv.org/html/2007.01908v2)
give $q+1,q,p-1$ marks at cyclic orders $q^2+q+1,q^2-1,p^2-p$,
respectively, for prime powers $q$ and primes $p$. These are
examples of constant distance from $\sqrt N$, not a classification:
at order $q^2$ for odd prime powers the parabola
$\{(x,x^2):x\in\mathbb F_q\}$ is Sidon in $\mathbb F_q^2$.
Its nonzero differences determine both $x-y$ and $x+y$,
and hence $x,y$. The classical [Erdős–Turán estimate](https://arxiv.org/abs/1310.5374)
for Sidon sets in integer intervals is a different statement.
Embedding a Sidon set from the first $\lfloor N/2\rfloor$ integers
into $\mathbb Z_N$ avoids collisions from wraparound, but the
interval asymptotic only gives $(1/\sqrt2+o(1))\sqrt N$ this way.
Even a group lower bound of $(1-o(1))\sqrt N$ would not on its
own guarantee the required additive accuracy.

[Eberhard's conjecture](https://arxiv.org/abs/2107.05744) that
dense Sidon sets originate from finite projective planes points
the other way: it predicts that Abelian groups of most orders
do not host even $(1-o(1))\sqrt N$ marks. That is conjectural,
and even a nonexistence theorem for dense Sidon sets would
exclude only this route, not arbitrary $C_4$-free graphs. The
finite screen gives no asymptotic verdict in either direction.
