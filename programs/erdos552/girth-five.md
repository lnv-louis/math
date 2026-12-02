# Girth-five cages and the square-root degree target

Write \(n(k,5)\) for the order of a \((k,5)\)-cage and \(v\) for
the order of a particular \(k\)-regular witness. The radius-two
ball in a graph of girth at least five and minimum degree \(k\)
has at least \(1+k+k(k-1)=k^2+1\) vertices. Equality in the
regular case gives a Moore graph. The Hoffman–Singleton theorem
allows only degrees \(2,3,7,57\); the first three occur and \(57\)
is open. The [Exoo–Jajcay survey](https://www.combinatorics.org/files/Surveys/ds16/ds16v3-2013.pdf)
gives the exact orders \(5,10,19,30,40,50\) for degrees \(2\)–\(7\).

The [House of Graphs table](https://houseofgraphs.org/meta-directory/cages)
lists the middle block below (snapshot 2026-12-02, including its
November 2026 updates). The last three rows are published
constructions of [Abajo–Araujo-Pardo–Balbuena–Bendala](https://doi.org/10.1016/j.endm.2018.06.042),
not a claim to have checked the latest record at those degrees.
Except at \(k=7\), these are witness orders (upper bounds on
\(n(k,5)\)), not proven cage orders.

| \(k\) | \(v\) | \(v-k^2-1\) | \(\sqrt v-k\) |
|---:|---:|---:|---:|
| 7 | 50 | 0 | 0.071 |
| 8 | 80 | 15 | 0.944 |
| 9 | 96 | 14 | 0.798 |
| 10 | 124 | 23 | 1.136 |
| 11 | 154 | 32 | 1.410 |
| 12 | 203 | 58 | 2.248 |
| 13 | 226 | 56 | 2.033 |
| 14 | 280 | 83 | 2.733 |
| 15 | 308 | 82 | 2.550 |
| 16 | 336 | 79 | 2.330 |
| 17 | 434 | 144 | 3.833 |
| 18 | 466 | 141 | 3.587 |
| 19 | 498 | 136 | 3.316 |
| 20 | 562 | 161 | 3.707 |
| 34 | 1800 | 643 | 8.426 |
| 35 | 1860 | 634 | 8.128 |
| 36 | 1920 | 623 | 7.818 |

For instance the degree-14 and degree-15 records are well above
orders \(196,225\). The degree-34 through degree-36 constructions
are likewise above \(1156,1225,1296\). In fact girth five forbids
degree \(k\) at order exactly \(k^2\), regardless of construction;
the relevant target there is \(k-O(1)\).

## What the infinite constructions give

- [Jørgensen, Theorems 11 and 17](https://doi.org/10.1016/j.disc.2004.08.029)
  uses relative difference sets, with witnesses of orders
  \(2q(k-2)\) and \(2(q-1)(k-2)\) at the upper endpoints
  \(k=q+2\) and \(k=q+3\), respectively (the latter for odd prime
  powers \(q\ge13\)). His construction at \(q=5,k=7\) is the
  Hoffman–Singleton graph.
- [Abreu–Funk–Labbate–Napolitano](https://combinatorialpress.com/ars-articles/volume-088-ars-articles/a-0-1-matrix-framework-for-elliptic-semiplanes/)
  give the semiplane incidence matrices. Their
  [girth-five paper](https://doi.org/10.1016/j.disc.2007.04.031)
  extends Murty's construction beyond degree \(q+2\); Murty's
  original \(q+2\)-regular graphs have order \(2q^2\) for powers
  \(q\) of primes at least five.
  [Funk](https://ese-journals.unisalento.it/index.php/notemat/article/view/i15900932v29n1supplp91)
  and [Abreu–Araujo-Pardo–Balbuena–Labbate](https://arxiv.org/abs/1111.3277)
  use incidence-graph amalgams. The latter paper gives
  \(2(q^2-1)\) vertices at degree \(q+3\) for
  \(q=13,17,19\) and primes \(q\ge23\), using type C rather
  than Jørgensen's type L.
- [Abajo–Araujo-Pardo–Balbuena–Bendala, Theorem 1.1](https://doi.org/10.1016/j.endm.2016.09.025)
  obtain \(n(k,5)\le2(q-1)(k-5)\) for every integer \(k\ge53\),
  where \(q\) is the least odd prime power with \(q+6\ge k\).
  In particular, \(q/k\to1\), by the prime number theorem, so
  this gives witnesses of order \((2+o(1))k^2\) for arbitrary
  degrees, not just prime powers. [Abajo–Balbuena–Bendala–Marcote](https://doi.org/10.1016/j.disc.2019.02.007)
  improve numerical bounds with more flexible type L amalgams;
  [even-field type C constructions](https://doi.org/10.1016/j.disc.2021.112343)
  also permit extra degrees inside the incidence fibres.

In these families the two sides of the incidence graph cost
roughly \(2q^2\) vertices at degree \(q+o(q)\). The bound on
order is useful for cages but gives degree only
\((1/\sqrt2+o(1))\sqrt v\), not constant deficit. The checked
literature supplies no infinite \(v\le k^2+O(k)\) family, even
if one allows \(k\) unrelated to prime powers. Such a family
would already contradict the open [Erdős–Simonovits leading-term
conjecture](https://www.erdosproblems.com/573): along its orders
it gives \(kv/2=(1/2-o(1))v^{3/2}\) edges with neither triangles
nor four-cycles, versus the conjectured coefficient \(1/(2\sqrt2)\).
[Ma–Yang](https://doi.org/10.1017/fms.2025.10100) give an
\(\Omega(v^{5/4})\) improvement over the bipartite extremal
number at all \(v\ge7\), but do not resolve that leading term.
This limitation concerns girth at least five; it does not
exclude near-square-degree graphs with triangles.

## Gap-order seed comparison

The [verified table](cage-seeds.csv) compares the best of 24
deletion samples and eight 120,000-proposal edge-repair runs
per order/parent pair against the [polarity baselines](gap-results.csv).
The parents are two House of Graphs records and type L amalgams.
The latter use the incidence condition \(x\cdot y=1\) on
two copies of the nonzero vectors over \(\mathbb F_q\).
Within each scalar-multiple class they add the edges
\(x\sim gx\) on one side and \(y\sim g^2y\) on the other,
where \(g\) generates \(\mathbb F_q^\times\). For the tested
primes \(q=11,17,19,29\), the cycles have length at least
five and the two sets of ratios \(\{g,g^{-1}\}\) and
\(\{g^2,g^{-2}\}\) are disjoint, as required in the type L
construction. The repair phase preserves \(C_4\)-freeness
but need not preserve triangle-freeness.

| Target \(N\) | \(\sqrt N\) | Best seeded \(\delta\) | Polarity baseline \(\delta\) | Seeded deficit |
|---:|---:|---:|---:|---:|
| 196 | 14 | 11 | 11 | 3 |
| 225 | 15 | 12 | 14 | 3 |
| 576 | 24 | 19 | 22 | 5 |
| 1156 | 34 | 22 | 30 | 12 |
| 1225 | 35 | 23 | 32 | 12 |
| 1296 | 36 | 24 | 34 | 12 |

At \(196\) the repaired amalgam ties the degree baseline but
has fewer edges (1159 versus 1286). The 19-regular type L
amalgam at \(576\) needs no deletion; its repairs improve the
edge count but not the minimum degree. No seed improves the
polarity baseline. The nine comparisons are heuristic lower
bounds, not optimality claims.

To reproduce, set `src` to the absolute directory containing
this note and run in a separate working directory:

    for graph in k12_g5_n203.g6 k13_g5_n226.g6; do
        curl -fLO "https://houseofgraphs.org/data/cages/$graph"
    done
    python3 "$src/cage_seeds.py" .
    clang++ -O3 -std=c++20 -Wall -Wextra -pedantic "$src/gap_search.cpp" -o gap_search
    for case in '196 L11' '196 k12_g5_n203' '225 L11' '225 k13_g5_n226' \
                '576 L17' '576 L19' '1156 L29' '1225 L29' '1296 L29'; do
        set -- $case
        ./gap_search --edge-seed "$2.edges" "$1" 24 120000 "$1-$2"
    done
    python3 "$src/cage_seeds.py" . --baseline "$src/gap-results.csv" |
        diff "$src/cage-seeds.csv" -

The verifier checks all six parents for regularity and girth
at least five, and the 18 emitted witnesses for \(C_4\)-freeness,
degree counts, minimum degree, and edge count.
