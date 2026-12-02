# Sidon sum graphs at prescribed orders

For a finite abelian group \(G\) of order \(N\), let \(S\subset G\)
be Sidon: all unordered sums (including doubles) are distinct.
Equivalently, all ordered differences of distinct marks are distinct.
Join distinct \(x,y\) when \(x+y\in S\). Two common neighbors would
give two ordered representations of the same nonzero difference.
The exact degree is
\[
d(x)=|S|-\mathbf 1_{\{2x\in S\}}.
\]
Consequently \(\delta=|S|\) if \(S\) avoids \(2G\), and
\(\delta=|S|-1\) otherwise. For odd \(N\), exactly \(|S|\) vertices
have the smaller degree. Writing \(G[2]=\{x:2x=0\}\), one has
\[
|S|(|S|-1)\le N-|G[2]|,
\]
since a nonzero involution cannot occur as a difference in either
direction. Within full-group Sidon sum graphs, the all-order
\(\sqrt N-O(1)\) degree target is equivalent to obtaining a Sidon
set of size \(\sqrt N-O(1)\) in some abelian group of every large
order \(N\).

## Known bounds and the all-order obstruction conjecture

For \(G=\mathbb Z/N\), these are modular Golomb rulers or planar
cyclic difference packings. Singer, Bose–Chowla, and Ruzsa give
sizes \(q+1,q,p-1\) at moduli \(q^2+q+1,q^2-1,p(p-1)\),
respectively (\(q\) a prime power, \(p\) prime). Noncyclic
constructions include the parabola in \(\mathbb F_q^2\) for odd
\(q\), and the Hughes construction of size \(q-2\) in
\((\mathbb F_q^\times)^2\); see
[Eberhard–Manners, §1](https://doi.org/10.37236/11191).

For arbitrary cyclic moduli, an unconditional lower bound is
\((1/\sqrt 2-o(1))\sqrt N\): take an integer Sidon set in an
interval of length \(\lfloor(N+1)/2\rfloor\), with size asymptotic
to the square root of that length, and reduce modulo \(N\).
The positive differences and their negatives occupy disjoint
residue ranges. The integer Erdős–Turán/Singer asymptotic does
not give \((1-o(1))\sqrt N\) modulo every \(N\).
[Buratti–Stinson, Theorems 2.1, 2.3 and 2.6](https://arxiv.org/html/2007.01908)
give the interval embedding, complete cyclic existence spectra
for sizes \(3\)–\(11\), and existence at all \(N\ge3k^2-1\)
for size \(k\). Exact existence is not monotone: size 6 exists
at 31, fails at 32–34, and exists at every modulus from 35.
[Delgado–Montejano–Ruiz–Trujillo](https://doi.org/10.1016/j.procs.2023.08.237)
prove infinitely many strict one-step drops in the cyclic maximum;
this does not give an unbounded square-root deficit.

**Conditional barrier.** Eberhard–Manners Conjecture 5.1 and
Corollary 5.5 would restrict near-optimal sets to group orders
\(q^2+q+1,q^2,q^2-1,q^2-\sqrt q,q(q-1),(q-1)^2\).
These forms cover only \(O(\sqrt X)\) integers up to \(X\).
Under their conjecture, even the weaker
\((1-o(1))\sqrt N\) all-order target fails for full-group sums,
including noncyclic groups. This is not an unconditional
obstruction or a result about induced subsets of larger graphs.

## Checked small orders and gap orders

[Exact table](sidon-small.csv): maximum size and resulting best
minimum degree for all abelian group types at \(5\le N\le100\).
Fix one mark at 0 by translation and enumerate sets in increasing
mixed-radix order, pruning on repeated signed difference classes
or involutions. To maximize degree at the maximum size, also check
whether a coset of \(2G\) can be missed, in which case translation
makes the graph loop-free. A smaller set cannot do better than
the maximum size minus one. For example, at \(N=81\),
\(C_3^4\) attains size 9 and degree 8, whereas \(C_{81}\) attains
size 8 and degree 7. At \(N=96\), \(C_2\times C_4\times C_{12}\)
attains degree 9 with a loop-free size-9 set; \(C_{96}\)
also attains size 9 but its best degree is 8.

[Gap table](sidon-gap.csv): checked lower-bound witnesses in
\(C_N\) and \(C_{\sqrt N}\times C_{\sqrt N}\).
The cyclic search seeds from Singer, Bose–Chowla and Ruzsa
sets, varying the invertible multiplier and cut point before
reducing to the target modulus. It keeps only compatible marks.
The noncyclic search seeds from nearby prime-field parabolas.
Both fill, remove marks and refill in randomized order. The
table's upper column is only the difference count, not a
claimed optimum for the heuristic rows.

| \(N\) | \(\sqrt N\) | Cyclic \(\delta\) | Product \(\delta\) | Best deficit | Recorded polarity deletion \(\delta\) |
|---:|---:|---:|---:|---:|---:|
| 196 | 14 | 11 | 11 | 3 | 11 |
| 225 | 15 | 12 | 12 | 3 | 14 |
| 576 | 24 | 19 | 17 | 5 | 22 |
| 1156 | 34 | 27 | 23 | 7 | 30 |
| 1225 | 35 | 28 | 24 | 7 | 32 |
| 1296 | 36 | 29 | 25 | 7 | 34 |

At \(N=27\), every abelian Sidon sum graph has minimum degree
at most 4, since a size-6 set would need 30 nonzero differences
and doubling is bijective. Even allowing a non-Sidon defining
set does not explain the [saved witness](min-degree-sat-witnesses.json):
maximum degree 6 would require six marks and hence exactly six
vertices of degree 5, but the witness has 24. This excludes a
full-group representation, not an induced sum subgraph on a
larger group.

## Reproduce

Build with a C++20 compiler, run the searches, and run the graph-only
Python verifier:

    clang++ -O3 -std=c++20 -Wall -Wextra -pedantic sidon_search.cpp -o sidon_search
    ./sidon_search exact 5 100 > sidon-small.csv
    ./sidon_search gap 196 1296 15000 > sidon-gap.csv
    python3 verify_sidon.py

Marks encode coordinates with the first factor as the least
significant mixed-radix digit. The verifier checks all witness
sums, reconstructs the graph and checks degrees and four-cycle
freeness. It also cross-checks the cyclic maxima against
Buratti–Stinson and the smallest cases by direct enumeration.
