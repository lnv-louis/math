# Minimum degree at orders 36–49

| Order $N$ | Largest minimum degree $\mu(N)$ | $\lfloor\sqrt N\rfloor-\mu(N)$ |
|---|---:|---:|
| 36–47 | 6 | 0 |
| 48 | 7 | −1 |
| 49 | 6 | 1 |

For $36\le N\le44$ the upper bounds follow from the exact values
of $R(C_4,K_{1,N-7})$ in [Boza, §3](https://arxiv.org/html/2409.12770#S3).
For $N=45,47$ the corresponding star values are 45 and 47 at
38 and 40 leaves, respectively ([Zhang–Chen–Cheng, Theorem 7](https://doi.org/10.1016/j.ffa.2016.11.012)).
Order 48 cannot attain minimum degree eight by the two-step count.
The adjacent order-49 upper bound is a [public computer-assisted
result](https://rjwalters.info/research/2026-erdos85-drop), with an
[independent verification](https://hexagonmath.org/pdf/2611.00091v2).
It is cited here, not rerun. There is no positive deficit in the
$d=6$ band; the drop at 49 is a finite positive-deficit benchmark
in the next band, not an asymptotic result.

The certificates for 36–39 come from House of Graphs 56942–56945
(saturated where needed). For 40–48, bounded deletion search on the
[48-vertex Cayley graph](https://hexagonmath.org/pdf/2611.00091v1)
found explicit deletion sets. Order 49 uses the Hoffman–Singleton
graph minus one vertex. The independent cycle-insertion verifier
tests the resulting saturated graphs.

## Recheck of the order-46 spectral certificate

The newer public [order-46 argument](https://github.com/zach7036/c4-star-ramsey/blob/86a1c5055eea5e3891b2eeaea6c7ee1b3977bd33/R_C4_K1_39.md)
is not peer-reviewed. The following checks its structural argument
and rational polynomial certificate, without relying on its SAT
status or reading the older Ramsey tables as exact at 39 leaves.

Minimum degree seven at order 46 forces 7-regularity by the local
defect identity, since the slack is three. At a vertex $v$, let $m_v$
be the number of edges in its neighborhood matching. The 42
distinct two-step endpoints include $2m_v$ neighbors of $v$, so
there are exactly $2m_v-4$ vertices outside $\{v\}$, its neighbors,
and its two-step endpoints. Thus $m_v$ is two or three.

If $m_v=2$, there are no outside vertices. Partition the vertices
at distance two from $v$ by their unique neighbor in $N(v)$. Pick
two matched neighbors $u,u'$ of $v$. Each member $x$ of the block
of $u$ has six neighbors among the seven blocks, at most one per
block by $C_4$-freeness, and none in the block of $u'$ (an edge
there would close a four-cycle through $u,u'$). Thus the block of
$u$ induces a perfect matching, impossible on its five members.
This forces $m_v=3$ at every vertex. There are 46 triangles, the
edges outside triangles form a perfect matching, and the cubic
defect graph $D$ consists of that matching plus the symmetric
relation of being outside the one- and two-step neighborhoods.
The latter relation has degree two.

With adjacency matrix $A$, write $P=6I-D$ so $A^2=P+J$ and
$PJ=3J$. The 45 nonprincipal eigenvalues lie in
$[-3,-\sqrt3]\cup[\sqrt3,3]$ and their first four power sums are
$-7,273,-67,1785$, by the two-path and triangle counts.
From $A^5=AP^2+364J$, their fifth power sum is
$\operatorname{tr}(AD^2)-615$, since $\operatorname{tr}(AD)=46$.
For adjacent $u,v$, neither vertex's partner in the matching can
be an outside vertex of the other (it is within two steps).
Their common defect neighbors are therefore exactly the vertices
for which $u,v$ are both outside. Each vertex has only two
outside vertices, so $\operatorname{tr}(AD^2)$ is twice an integer
in $[0,46]$.

Run **python3 verify_degree_six.py**. It verifies the two published
polynomials that bound the indicator of a positive eigenvalue on
the required intervals, using exact rational Bernstein coefficients
on intervals with endpoints $\pm433/250$ and $\pm3$. Substitution
of the power sums bounds the integer positive eigenvalue count
strictly between 21 and 22, excluding degree seven at order 46.
