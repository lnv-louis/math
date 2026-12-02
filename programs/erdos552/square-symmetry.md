# Orbit restrictions for a degree-ten graph on 100 vertices

Any \(C_4\)-free graph on 100 vertices with minimum degree ten is
[10-regular](square-orders.md). Its automorphisms of order five
fix either zero or five vertices. To see this, let \(F\) be the
fixed set, \(f=|F|\), and let \(M\) be the moved set. A moved
vertex can have at most one fixed neighbor: otherwise it and
its image would share two fixed neighbors. The subgraph on
\(M\) has minimum degree at least nine, so the two-step bound
gives \(100-f\ge 9\cdot8+1=73\). Thus \(f\le25\) since \(f\)
is a multiple of five. Every fixed vertex has fixed-neighbor
count divisible by five, because its moved neighbors come in
quintuples. If \(10\le f\le20\), the fixed set is independent:
any nontrivial component would have minimum degree at least
five and require at least 21 vertices. Independence would
require \(10f\le100-f\), a contradiction. If \(f=25\), the
fixed graph has average degree at least \(10-75/25=7\).
Convexity applied to \(\sum_{v\in F}\binom{d_F(v)}2
\le\binom{25}2\) rules this out. If \(f=5\), the fixed set is
independent, and each fixed vertex is joined to two distinct
quintuples, no quintuple used twice.

These restrictions also imply that **every faithful action
of \(C_{25}\) or \(C_5^2\) must be free**:

- For \(C_{25}\), all points in orbits of size less than 25
  are fixed by the subgroup of order five. Their number is
  a multiple of 25 and therefore must be zero.
- For \(C_5^2\), write \(a\) for the number of globally fixed
  vertices and \(b_H\) for the number of five-vertex orbits
  whose stabilizer is the line \(H\) (a subgroup of order
  five). Then \(a+5b_H\) is zero or five for every line.
  If \(a=5\), all \(b_H\) vanish and the other 95 vertices
  cannot be partitioned into 25-vertex orbits. So \(a=0\),
  and each \(b_H\le1\). There are six lines, and the
  number of small orbits is a multiple of five. If nonzero,
  there must be five small orbits and three free orbits.
  Each small orbit is independent because it is the fixed
  set of its stabilizer. Two different small orbits cannot
  be adjacent: the group acts transitively on their cross
  pairs, so any edge would force a \(K_{5,5}\).
  A small orbit is therefore adjacent to exactly two free
  orbits. In each adjacent free orbit its five vertices
  have disjoint neighborhoods (each moved vertex has at
  most one neighbor fixed by \(H\)). By equivariance these
  neighborhoods are the five cosets of \(H\) in \(C_5^2\).
  If two small orbits contact the same two free orbits,
  cosets of their distinct stabilizers meet in one point
  in each free orbit, giving a \(C_4\). Five small orbits
  cannot use distinct pairs of three free orbits, a
  contradiction.

## Edge-orbit SAT

[orbit_degree.py](orbit_degree.py) encodes exact degree and
codegree at most one using one variable per unordered edge
orbit and checking one representative per vertex or vertex-pair
orbit. A path monomial that would make two distinct common
neighbors at once is forbidden. Each action is a union of right-sized
copies of the left regular action and, where specified,
globally fixed vertices. In a free orbit that contacts the
first vertex, equivariant relabeling makes its zero label
a neighbor. For \(C_5\) with five fixed vertices the ten
contact orbits above are assigned to the first ten free
orbits.

| Group | Fixed vertices | Conflict budget | Result at \(N=100,d=10\) |
|:---|---:|---:|:---|
| \(C_4\) | 0 | 200,000 | Budget |
| \(C_5\) | 0 | 200,000 | Budget |
| \(C_5\) | 5 | 200,000 | Budget |
| \(C_{10}\) | 0 | 200,000 | Budget |
| \(D_{10}\) (order ten) | 0 | 200,000 | Budget |
| \(C_{25}\) | 0 | 1,000,000 | Budget |
| \(C_5^2\) | 0 | 1,000,000 | Budget |

No run in the table decides its case. For comparison, on 36
vertices the free \(C_3\) action admits degree six (the
[lift witness](square-structure.md)); the free \(C_{12}\)
encoding returns UNSAT within 200,000 conflicts (solver result,
no independently replayed proof trace).

    python3 orbit_degree.py 100 10 5 --fixed 5
    python3 orbit_degree.py 100 10 5 5 --budget 1000000
    python3 orbit_degree.py 36 6 12
    python3 -c 'from orbit_degree import check_encoding; check_encoding()'
