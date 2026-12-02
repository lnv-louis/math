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
