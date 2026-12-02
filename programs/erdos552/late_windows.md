# Exact minimum degrees in two late square windows

Write $\mu(N)$ for the largest minimum degree of an $N$-vertex
$C_4$-free graph. Saturation does not change this maximum: extend a
witness by adding edges as long as it remains $C_4$-free. For $s$ star
leaves, $R(C_4,K_{1,s})\le N$ if and only if $\mu(N)\le N-s-1$,
since the complement degree of a vertex of degree $k$ is $N-1-k$.

The values below combine saturation certificates with exact Ramsey
values listed by [Boza, §3](https://arxiv.org/html/2409.12770#S3).
The computer check verifies the graph certificates; the upper bounds
use those cited results, not a new exhaustive graph census.

| $N$ | $\lfloor\sqrt N\rfloor$ | $\mu(N)$ | Deficit | Upper bound via $s$ |
|---:|---:|---:|---:|---:|
| 22 | 4 | 4 | 0 | 17 |
| 23 | 4 | 4 | 0 | 18 |
| 24 | 4 | 4 | 0 | 19 |
| 31 | 5 | 5 | 0 | 25 |
| 32 | 5 | 5 | 0 | 26 |
| 33 | 5 | 5 | 0 | 27 |
| 34 | 5 | 6 | −1 | 27 |
| 35 | 5 | 6 | −1 | 28 |

The certificates for orders 22–24, 31, 33 and 34 come from the
[Afzaly–McKay extremal graph catalogue](https://users.cecs.anu.edu.au/~bdm/data/extremal.html#c4).
For order 32, delete two vertices with no common neighbor from the
6-regular [House of Graphs 53036](https://houseofgraphs.org/graphs/53036)
(vertices 0 and 7 in its API ordering) and saturate. Each remaining
vertex loses at most one neighbor. The order-35 witness is
[House of Graphs 56941](https://houseofgraphs.org/graphs/56941), used
by Boza in Lemma 9. Run **python3 verify_late_windows.py** to check
the graph6 certificates and the conversion of the cited upper bounds.

No order in these two windows has positive deficit. In particular,
the second window has $d=5$ and $d+1=6$ is not a prime power; that
hypothesis alone cannot force a positive deficit at every late order.
