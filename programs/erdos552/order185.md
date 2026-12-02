# Order 185

## Constructions

Deleting vertices $0,2,26$ from the [order-188 repaired sum
graph](above_polarity.md) gives a $C_4$-free graph of minimum
degree 11. The three vertices have pairwise disjoint
neighborhoods, so no survivor loses two neighbors. The
verifier **verify_above_polarity.py** checks the final degree.
No minimum-degree-12 graph was found.

An Abelian Sidon search at each host order from 186 to 200,
together with stored cyclic repairs, supplied eleven
minimum-degree-12 hosts to an induced-deletion SAT model.
All eleven were UNSAT for deletion to order 185 at degree 12.
The model uses one variable per deleted vertex, fixes the
deletion count, and at every survivor $v$ permits at most
$\deg(v)-12$ deleted neighbors. This conclusion is about the
eleven fixed hosts, not all graphs of those orders.

From $\mathrm{ER}_{13}$ with two new vertices, release all
old edges at $0$, $2$, or $4$ selected old vertices and release
15%, 25%, or 35% of the remaining edges. With two seeds per case,
all 18 bounded SAT rewiring runs reached the 3,000-conflict
budget. The released edges could be replaced by any edges
compatible with the still-fixed ones. This does not exhaust
unrestricted rewiring.

Dihedral Cayley graphs cannot supply a nearby host of minimum
degree 12. Any nonidentity rotation $a$ and reflection $r$ in
an inverse-closed generating set give two two-step paths to
$ar=ra^{-1}$, hence a four-cycle. With only rotations the
generating set is Abelian and has size at most two; with only
reflections the graph is bipartite, and degree $k$ on $2m$
vertices requires $k(k-1)\le m-1$. Thus $k\le10$ in this range.
See the nearby Cayley search below for further nonabelian cases.

Disjoint unions and gluing at one vertex cannot reach degree
12 at this order: deleting a cut vertex leaves at least two
components of minimum degree at least 11, each of order at
least $11\cdot10+1=111$ by the two-path count. Nontrivial
blow-ups of edges with at least two copies of both ends
create a $C_4$. A less rigid construction tried five independent
37-vertex fibers, with three sum matchings over $\mathbb Z_{37}$
between each pair. Annealing penalized repeated two-step
differences within each pair of endpoint fibers. Four seeds
with 100 restarts each found no zero-cost labeling.

## Upper bound: no minimum degree 14

The [local defect identity](structure.md) with threshold 14
has slack $184-14\cdot 13=2$. One unit of excess would cost
13 at that vertex. Thus any graph with minimum degree at least
14 would be 14-regular, and its defect graph $D$ would be
2-regular (a disjoint union of cycles). For the respective
adjacency matrices, $A^2=13I+J-D$, so $A$ commutes with $D$.

The eigenvalues of $D$ are of the form $\theta=\zeta+\zeta^{-1}$
for roots of unity of order at most 185. On constants $A$ has
eigenvalue 14. On the rest of the $\theta=2$ eigenspace its
eigenvalues are $\pm\sqrt{11}$, and on the $\theta=-2$ eigenspace
they are $\pm\sqrt{15}$. In both cases the multiplicities
balance by rational conjugacy; the spaces are rational.

For $\zeta$ of order $m\ge3$, put $K=\mathbb Q(\theta)$ and
$B_m=\operatorname{Norm}_{K/\mathbb Q}(13-\theta)$. If $B_m$
is not a square, then $13-\theta$ is not a square in $K$.
On the $\theta$ eigenspace, the two possible adjacency eigenvalues
are therefore conjugate over $K$. Conjugation fixes $\theta$
and the rational matrices (equivalently, the ranks of the two
joint eigenvalue systems agree), so the multiplicities balance.

Here all the required norms are nonsquares. To compute them
exactly, write $r+r^{-1}=13$, and $T_j=r^j+r^{-j}$. The
recurrence is $T_0=2$, $T_1=13$, $T_j=13T_{j-1}-T_{j-2}$.
The product over the $m$-th roots of unity of
$13-\zeta-\zeta^{-1}=(r-\zeta)(r-\zeta^{-1})/r$ is $T_m-2$.
Grouping the factors by root order thus gives

$$
T_m-2=11\cdot15^{\mathbf 1[2\mid m]}
\prod_{d\mid m,\ d\ge3} B_d^2 .
$$

Each $B_d$ is positive because the real conjugates of $\theta$
lie in $[-2,2]$. **python3 verify_order185.py** recovers the
norms by exact division and checks nonsquareness for all
$3\le m\le185$. All nonprincipal contributions to $\operatorname{tr} A$
therefore vanish, leaving trace 14, contrary to the zero
diagonal. Consequently **$11\le\mu(185)\le13$**.

## Far vertices and bounded SAT at degrees 12 and 13

For a degree-$k$ root, write $p$ for the matching size inside
its neighborhood and $e$ for its neighbors' total excess
above $k$. The [rooted layout calculation](order184.md) gives
exactly $184-k^2+2p-e$ vertices at distance more than two.
At $k=12$, local slack 52 gives maximum degree 16, hence
$e\le48$ and at least $\max(0,2p-8)$ far vertices. In
particular $p=5$ and $p=6$ force at least two and four,
respectively. At $k=13$, slack 28 gives maximum degree 15
and hence at least $\max(0,2p-11)$ far vertices.
The prohibition on edges between paired branches and the
lower bound on their edges to the far set carry over unchanged.

Run **python3 rooted_order184.py 12 6 --order 185**
for one symmetry-broken case. All seven choices of $p$
at each of $k=12,13$ reached the 10,000-conflict limit
without a decision. The cases represent all graphs of the
corresponding minimum degree, not only rewired hosts, but
the budget stops do not rule out degree 12 or 13.

## Minimum degree 13: irregularity and a high-degree packing bound

A 13-regular graph on 185 vertices is impossible by handshaking,
so no defect-spectrum calculation is needed in the regular case.
Write $a,b$ for the counts of vertices of degrees 14 and 15.
All degrees are in $\{13,14,15\}$ by the local defect bound.
Handshaking gives $a$ odd, and summing defect degrees gives
$26a+54b\le185\cdot28=5180$.

For the set $B$ of degree-15 vertices
let $t$ count twice its internal edges, $u$ its edges to
degree-14 vertices, and $v=15b-t-u$ its edges to degree-13
vertices. Each degree-15 vertex has neighboring excess at
most four, so $2t+u\le4b$. Each degree-14 vertex has neighboring
excess at most 16, so $u\le8a$. Each pair in $B$ has at most one
common neighbor. The sum of $\binom{|N(w)\cap B|}{2}$ over all
$w$ is therefore at most $\binom b2$. For a class of size $s$
receiving $j$ incidences this sum is at least
$s\binom q2+rq$ where $j=sq+r$, $0\le r<s$: moving an incidence
from an entry at least two larger to a smaller entry reduces
the sum. Apply this to $(j,s)=(t,b),(u,a),(v,185-a-b)$.
`verify_order185.py` checks the resulting integer inequalities,
including $v\le13(185-a-b)$ and $t$ even. They allow $b=0,\ldots,44$;
these are feasible counts for the inequalities, not graphs.

Accounting for edges outside triangles improves the bound to
**$b\le36$**. The neighborhood of an odd-degree vertex induces a
matching, so at least one incident edge is not in a triangle and
is therefore a defect edge. Thus the sum of defect degrees is
at least $185-a$, strengthening the total bound to
$25a+54b\le4995$. A degree-15 vertex has defect degree $4-e$
where $e$ is its neighboring excess; hence $e\le3$ and it has
at most one degree-15 neighbor. In the above enumeration this
replaces $2t+u\le4b$ by $2t+u\le3b$ and adds $t\le b$.
Locally, the number of far vertices at a degree-15 root is
$-11+2p-e$, so $p$ is six or seven; if the root has a degree-15
neighbor then $e\ge2$, forcing $p=7$ and at most one far vertex.

The [odd-square cubic](odd_square.md) does not transfer even
when $b=0$. For the degree-14 indicator $h$ and $z=Ah$ we have
$A\mathbf1=13\mathbf1+h$ and $Az=13h+a\mathbf1-Dh$.
The candidate span $\langle\mathbf1,h,z\rangle$ is invariant
exactly when $Dh$ belongs to it. For instance, if $a=1$,
$Dh$ is a zero-one vector supported on 16 of the 184 lower-degree
vertices. But any zero-one vector in that span is constant on
each of the lower-degree classes of size 14 and 170 defined by
adjacency to the exceptional vertex. No union of those two
classes has size 16. Thus even the one-exception degree pattern
does not yield that cubic, and the packing conditions do not
exclude the pattern. The minimum-degree-13 exclusion is open.

## Spectral restrictions at degree 12

Handshaking allows the regular case. Its defect graph
would be 52-regular and connected, with Laplacian gap at least
$185-12^2=41$ by the [regular identity](spectral.md). That
identity does not enumerate the defect eigenvalues as it did
for the 2-regular case. In the irregular case the unknown
degree-excess diagonal likewise prevents the regular spectral
reduction.

In particular $D$ cannot be strongly regular. Its parameters
would satisfy $132\mu=52(51-\lambda)$, leaving only
$(\lambda,\mu)=(18,13)$ with $\mu>0$ (connectedness).
The two nonprincipal eigenvalues would be the irrational
conjugates $(5\pm\sqrt{181})/2$. Equal multiplicities would
give trace $52+92\cdot5$, not zero.

More generally write $f$ for an irreducible factor over
$\mathbb Q$ of the characteristic polynomial of $D$ on
$\mathbf1^\perp$. For a root $\theta$ of $f$, the corresponding
adjacency eigenvalues square to $11-\theta$. If this is
nonsquare in $\mathbb Q(\theta)$ then the two eigenvalues
are conjugate over that field, so the contribution to the
adjacency trace from that eigenspace is zero. Consequently
at least one factor must have $11-\theta$ a **nonzero square**
in $\mathbb Q(\theta)$ and unequal multiplicities of the two
lifts; all nonprincipal contributions must sum to $-12$.
This does not exclude arbitrary 52-regular defect graphs.

## Nearby nonabelian Cayley search

`nearby_cayley185.py` tests inverse-closed generating sets for
78 explicit nonabelian group models of orders 186–196. These
include split extensions of cyclic groups by cyclic groups,
the order-27 Heisenberg group times $C_7$, and several products
with $Q_8$, $A_4$ or $S_4$. The list is not an isomorphism census
and can include duplicates.

A degree-12 Cayley host cannot work: a surviving vertex could
lose no neighbors, so the deleted set would be a nonempty union
of components. Each component would need at least
$12\cdot11+1=133$ vertices, which leaves room for only one.
Thus the search requires host degree at least 13. Translation
reduces the four-cycle test to uniqueness of nonreturning
two-step endpoints from the identity. The SAT variables select
inverse-orbits, and clauses prohibit pairs of two-step walks
with the same nonidentity endpoint.

At 3,000 conflicts per solve, 31 models were UNSAT and 47
were undecided; no host passed the Cayley stage, so the deletion
solver was not reached. This is not a group-wide nonexistence
result across all nearby orders. On independent small-model
checks of orders 8, 10 and 21, every inverse-closed subset
agreed with a direct graph four-cycle test.

A second pass at 30,000 conflicts on the 47 undecided models
ruled out a further 26, with 21 still undecided and no host found.

## Full-edge annealing from nearby witnesses

`rewire185_seeds.py` generates seeds from the order-184
12-regular witness plus an isolated vertex, and from the
order-188 repair minus vertices $0,2,26$. Its `--check` mode
counts degree deficit and four-cycles independently of the
annealer. `rewire185.cpp` proposes additions, removals and
one-edge replacements without fixing any old edges. Its score
is three times total degree deficit below 12 plus four times
the number of four-cycles.

Four random seeds per host, each with 24 restarts of two million
steps, found no witness. The best verified four-cycle-free
iterates had total deficit four from the order-184 seed and
eleven from the order-188 seed, down from 12 and 29 respectively.
A deficit is a sum over vertices, not an upper bound on $\mu$.

## Exact neighborhood repair of the deficit-four checkpoints

In both best order-184-seeded checkpoints the entire deficit
is at vertex 184, of degree eight. Inserting an edge at that
vertex closes a four-cycle for every one of its 176 nonneighbors.
The first checkpoint has 2–8 three-edge paths to each such
nonneighbor and the second has 3–8. For a fixed endpoint pair
these paths are edge-disjoint: sharing a first or last edge
would give two common neighbors for a pair, and sharing an
internal edge in reverse order would give two common neighbors
for the endpoints. Thus an insertion to a given nonneighbor
forces at least that many deletions from the checkpoint.

Even replacing the full neighborhood of vertex 184 does not
help while the induced graph on the other vertices is fixed.
Its new neighbors must form a clique of the defect graph of
that induced graph, and conversely any such clique can be its
neighborhood without introducing a four-cycle. The current
neighborhood gives a clique of size eight; an exact bitset
clique test in `repair185.py --inspect` excludes size nine
on both checkpoints.

`repair185.py` also allows edges inside a sampled neighborhood
to change, keeping all other edges and nonedges fixed. All
80 such problems on the two checkpoints, with region sizes
16, 24, 32, 48 and 64, were restricted UNSAT. The boundary
variant additionally frees all cross-region edges: 1 of its
48 cases (region sizes 8, 12, 16 and 22) was restricted UNSAT,
and 47 reached the conflict budget. No witness was found.
These experiments apply only to the sampled checkpoints
and masks; they do not exclude minimum degree 12.

## Exact degree-14-root cubes for minimum degree 13

A degree-14 vertex exists by handshaking if the minimum
degree is 13. Fix one as the root and its neighborhood
matching of size $p\in\{0,\ldots,7\}$. Sort the two excesses
within each pair, the resulting pair types, and the excesses
of unpaired neighbors. Since the maximum degree is 15, the
excesses are in $\{0,1,2\}$. Fix each complete second-neighbor
branch on consecutive labels, of size $12+x$ or $11+x$
according as the parent is unpaired or paired. The far set has
size $2+2p-\sum x$. This gives **4,638** structural cubes; every
graph in the target class can be relabeled into a listed cube.

In a branch of size $s$, edges to a nonpartner branch of size
$t$ form a matching of size at most $\min(s,t)$; within the
branch a matching supplies at most $2\lfloor s/2\rfloor$ degree
incidences. After counting the parent edges as well, the
remaining incidences needed to reach degree 13 must go to
the far set. Their count per branch is at most $|F|$, and
their total is at most $15|F|$. This rules out **550** cubes
without SAT.

For the other **4,088**, `rooted_cubes185.py` generates
exact CNFs. Degree bounds and the cap on degree-15 vertices
are imposed directly; common-neighbor indicators enforce
$C_4$-freeness. Lex leaders compare against swaps within
branches and the far set, and against branch and branch-pair
swaps preserving parent degrees and the root matching. The
global lexicographic minimum in each orbit satisfies all
these comparisons. `verify_rooted_cubes.py` checks the model
with Kissat 4.0.4 at orders 17–24, recovering degree 4 and
excluding degree 5 at each order.

A 12-worker pilot used 12 cubes spanning all eight matching
sizes. None closed at 35 seconds of Kissat time; rerunning
the same 12 at 240 seconds still closed none. These formulas
had 10.1–11.6 million clauses. The latter pass took about
250 seconds including generation on each worker. At this rate
a capped pass over all 4,088 cubes would take about 24 hours
on 12 cores, with no evidence that the cap is enough for a
refutation. The large run was stopped at the pilot:
**550 structural closures, zero additional SAT closures,
4,088 open cubes**.

The neighborhood-only relaxation can satisfy the degree
conditions. In the $p=0$, all-excess-zero cube, there are
14 branches of size 12 and two far vertices. Pair off the
branch indices; between every two nonpaired branches join
corresponding positions. Attach each far vertex to 13 branches
at a separate position. Each outer vertex meets each branch
at most once, which prevents four-cycles through the root
or its neighbors, and all degrees are between 13 and 14.
But four-cycles wholly among outer vertices remain. The same
checker verifies this example; it is not a $C_4$-free witness.

### Second-root split

For each surviving first-level cube, select a root neighbor $u$
of highest degree, preferring a paired neighbor on ties. Write
$k=\deg u$, $b\in\{0,1\}$ for whether $u$ is paired in the
first neighborhood, $m$ for the matching size inside its
second-neighbor branch, and $e_0$ for the excesses of its
already fixed neighbors (the first root and, if paired, the
partner). Its neighborhood matching has size $m+b$. If its
branch vertices have total excess $s$, then the far count at
$u$ is $184-13k+2(m+b)-e_0-s$. Also, its defect degree is
$184-12k-e_0-s$, at least one if $k$ is odd. These give an
upper bound on $s$ and rule out any $m$ with negative slack.
Relabel within that branch to fix its internal matching on
consecutive pairs, excluding all its other edges; retain
lex leaders only for swaps that preserve the new matching
and the distinguished branch.

The resulting **9,132** deep cubes lose **697** more to branch
capacity using the fixed $m$, leaving **8,435** exact CNFs.
`verify_rooted_cubes.py` checks that this extra split preserves
the small-order decisions at orders 17–24.

At 30 seconds of Kissat time, a uniform sample of 50 deep
cubes closed none. Mean elapsed time including CNF generation
was 39.77 seconds per cube, or 7.77 hours for one capped pass
on 12 workers. Retrying 12 of those cubes at 170 seconds of
Kissat time likewise closed none; the mean was 178.81 seconds,
projecting to 34.91 hours for a capped pass. **Neither estimate
is a time to settle the open cubes**, so no full sweep was
launched. The checkpoint stores budget-limited cubes as open.

Splitting additionally on the exact child excess would
create up to 39,845 leaves before new pruning.

### Incremental SAT

`incremental185.py` keeps one CaDiCaL 1.9.5 solver per
first-level profile. Assuming a selector fixes the branch matching
and its excess cap; learned clauses persist between selectors.
The initial formula enforces common-neighbor uniqueness for pairs
with an endpoint at the root or in its neighborhood. For each model
of that relaxation, add constraints for up to 256 violating outer
pairs; these constraints also persist across selectors. UNSAT in
any relaxation refutes that cube; SAT is reported only after checking
the entire graph. The tool tries both signs of up to 12 branch-edge
pivots by unit propagation and splits on the one that forces the
most assignments on the weaker side, preferring a propagating
conflict. A parent closes only when both children close.

With seed 552185, sample 24 profiles uniformly among those with
at least two open matching sizes. Across 12 workers the initial
formulas contained 2.12–2.24 million clauses, versus roughly
10–11 million for the earlier eager formulas. Mean build time
was 1.55 seconds per profile. None of the 58 second-level cubes
closed at a 15-second soft cap and 30,000 conflicts. Splitting
one open cube per profile generated 48 child attempts at a
10-second soft cap: no child closed, and both signs of every
chosen pivot survived propagation. No attempt even produced a
model of the initial relaxation. Time limits are checked between
conflict-limited calls, so the measured mean times exceeded the
caps: 29.54 seconds per second-level cube and 27.53 per child.
Extrapolating those times to all 4,088 profiles, 8,435 matching
cubes and two children per profile gives a **capped pass of
about 11.1 hours**, not an estimate for an exact refutation.

A four-profile follow-up ran with four workers, a 60-second
soft cap on matching cubes, and 30 seconds per child down to
depth two. All 18 matching cubes remained open (mean 61.02
seconds). Propagation closed two of the 22 child attempts, both
under matching size zero of profile 0; the surviving subtree
remained open. Two profiles reached models of the relaxation
and required 13 rounds of additional pair constraints in total.
No full sweep was launched: solver reuse substantially reduced
setup cost, but none of the tested matching cubes closed. A larger
exact run should wait for constraints that couple the interbranch
matchings to the common-neighbor counts among outer vertices.

The small-order check (`incremental185.py --verify`) recovers
degree 4 and excludes degree 5 at 17–24, using 17 assumption
cubes and 78 rounds of lazy constraints.

An eager variant preloads the constraints for two outer vertices
in the same branch (their parent is already one common neighbor,
so no other one is allowed) and for pairs with one endpoint in the
distinguished branch (two interbranch two-step paths with the same
endpoints are incompatible). This strengthens the initial lazy
relaxation without changing the full problem. On profiles 4205,
3265 and 3293, all 11 matching cubes remained open at a 90-second
soft cap (mean 90.82 s); all six lookahead children also remained
open at a 20-second cap (mean 22.93 s). No relaxed model was found.
The eager small-order check still recovered degree 4 and excluded
degree 5 at orders 17–24. There is no evidence for scaling this
variant to a full sweep.

### Fresh construction seeds and coordinated exchanges

`fresh185.py` tries 40 sampled deletion sequences per sum host at
188, 189, 191, 192, 197 and 199, keeping the least total degree
deficit at 185. It also makes two shuffled greedy graphs from
scratch and three `ER_13` variants, trimming 8, 12 or 16 edges
before greedily attaching two new vertices. In `rewire185.cpp
--c4-free` a proposed new edge is blocked exactly by the existing
three-edge paths between its endpoints. The move removes up to
four edges hitting all such paths, favoring removal from vertices
with surplus degree, then inserts the new edge. If the move is
rejected, all deletions are undone. Best graphs are checkpointed
atomically. This is a bounded annealing method, not an exhaustive
search over C4-free graphs.

Eleven workers completed 120 restarts of one million proposals
each. The best sum seed reached total deficit 7; both random
greedy seeds stayed above 200. Two of the polarity seeds
reached total deficit 4, tying the old record but dividing it
between two vertices of degrees **9 and 11**, rather than
one vertex of degree 8. The remaining 183 vertices have degrees
at least 12. The independent verifier found no four-cycles.
The exact root-only repair check shows that neither deficient
vertex can raise its degree with the graph on the other 184
vertices fixed. These are new starting points for changing
multiple neighborhoods together, not lower-bound witnesses.

A longer warm start improved the record to **total deficit 3**
from `er13-2`: the two added vertices have degrees 10 and 11.
The order-188 deletion warm start also improved to deficit 4.
For the new record, the independent cycle count is zero and the
exact root-only bound is still the current degree at both
deficient vertices. Repair therefore requires replacing edges
in at least two neighborhoods together.

### Joint repair of the deficit-three checkpoint

`joint_repair185.py` frees edges from nested vertex sets rooted
at vertices 183 and 184. Their full radius-one union has 21
vertices, and radius two has 157. Between those radii the order
prioritizes vertices on the blocking paths to the least-blocked
candidate neighbors. In addition to inside-only and full boundary
masks, the joint mask frees all pairs incident to either root,
plus pairs within the selected region. All other edge and nonedge
decisions agree with the checkpoint.

The exact two-root boundary case is UNSAT. Independently, removing
both roots leaves a fixed 183-vertex graph in which any new vertex's
old neighbors have to form a clique in the graph joining pairs
with no common old neighbor. The largest such clique has size 10
by exhaustive search using `repair185.py:has_clique`. Even joining
the two new roots to each other gives each degree at most 11.
Thus any repair must also alter the core, not just replace both
neighborhoods.

For this checkpoint, the largest refuted nested mask frees pairs
inside an 80-vertex region in inside mode, and all root-incident
pairs plus those inside a 64-vertex region in joint mode. The
selected larger masks remain open. The full boundary mask at
radius one (21 vertices) was still undecided after a
three-million-conflict cap; the inside and joint radius-two
masks (157 vertices) were also budget-limited. These refutations
apply only to the listed masks and their subsets, not to all
masks of those sizes. The first batch found no witness.

Two further polarity warm starts reached total deficit 3 and
their checkpoints were fed automatically into the same repair
pipeline. Each new checkpoint's joint 48-vertex mask was
also UNSAT; no degree-12 witness has emerged.

### Jointly choosing a polarity core and both attachments

`polarity_attachments185.py` allows arbitrary deletions of edges
of `ER_13`, fixes every old nonedge, and chooses both new
neighborhoods simultaneously. If an old vertex $v$ had original
degree $d(v)$ and has $a(v)$ new neighbors, then at most
$d(v)-12+a(v)$ old edges at $v$ can be deleted. For either
attachment set, at most one old neighbor of $v$ may remain both
adjacent to $v$ and attached to that root. Hence the original
neighbors of $v$ contain at most $1+d(v)-12+a(v)$ members of
each attachment set. The CNF uses this bound in addition to
enforcing degrees and all possible new four-cycles. It covers
both choices for the edge between the roots. Six runs compared
unrestricted old-edge trimming, a cap of 16 old deletions, and
requiring one new root to reach degree 13. All six reached their
150-second budget without a decision. In particular this does
not exclude even the fixed-old-nonedge family.

### Cyclic voltage lifts of simple circulant quotients

`voltage185.py` assigns arbitrary voltages modulo 5 to the
edges of a simple 37-vertex quotient; the resulting graphs are
not required to be Cayley graphs. For prescribed distinct
quotient endpoints, the voltages of the two-step paths must be
distinct. If two coincide, one can follow their lifts from the
same vertex to the same endpoint, forming a four-cycle. In a
simple base, a four-cycle in the lift necessarily projects to
a four-cycle: immediate backtracking along a single lifted
matching would repeat a lift vertex. Consequently pairwise
distinct two-step voltages also suffice.

A lift preserves degrees. The suggested simple 5-vertex
quotient over `Z_37` has degree at most 4, and a simple
C4-free 37-vertex quotient has minimum degree at most 6 by
the two-path bound. For the cyclic 5-lift over a general
37-vertex quotient, the base may contain four-cycles, but any
pair has at most five common neighbors.

Of the 18,564 degree-12 circulants on 37 vertices, only 156
satisfy this common-neighbor cap. Multiplying all offsets by
a unit gives 10 representatives. For each pair with exactly
five common neighbors, the five path voltages must be all of
`Z_5`, so their sum is zero. Normalize a spanning tree's
voltages to zero and row-reduce these linear equations. In
cases 3, 5, 7, 8 and 9 they force a collision between two
particular paths, proving these bases cannot lift. SAT also
refuted cases 1, 2 and 4 in the 120-second pilot, and case 6
on follow-up (1,824,165 conflicts). Only case 0, with offsets
$\{\pm1,\pm2,\pm3,\pm9,\pm12,\pm16\}$, remains open; it
reached the 240-second budget without a decision. All conclusions
concern the chosen circulant bases and cyclic voltages, not
arbitrary lifts.

To test nearby deletion hosts at 190 and 195, enumerate simple
circulant bases on 38 and 39 vertices, respectively. None of
the degree-13 or degree-14 bases at 38, nor any degree-14
base at 39, meets the five-common-neighbor cap. Higher degrees
reduce to one of those cases by dropping pairs of offsets.
An even-order base of odd degree includes the antipodal
offset. Thus any such C4-free lift with minimum degree at
least 12 is exactly 12-regular. It is connected: every component
of minimum degree 12 has order at least 133, and two such
components do not fit at 190 or 195. Deleting a nonempty proper
set therefore loses an edge at a surviving vertex and cannot
leave minimum degree 12. No deletion host exists in these two
circulant five-lift families.

### Permutation voltages and switched quotients

Both 5 and 37 are prime: there is no noncyclic regular voltage
group of either order. A permutation voltage need not be a
regular action. But any lift of a *simple* five-vertex base,
even by arbitrary permutations on 37 points, has maximum
degree at most four. This does not apply to parallel-edge
matchings. A bounded heuristic on the five-vertex base with
three parallel edges on every pair assigned shifts over
`Z_37`: 720 restarts of 150,000 proposals left a best score of
18. The score counts pairs of coincident two-step shifts
for each unordered pair of fibers, including nonbacktracking
returns to a single fiber and the forbidden zero return.
The search is not an exclusion.

For a simple 37-vertex base, two distinct two-step path
permutations must disagree at each input point. In particular,
if all edge permutations are affine over `F_5`, these path
permutations must have equal slope: two affine functions with
different slopes agree at exactly one input. Thus the oriented
product of slopes on every base four-cycle is one. Write
these slopes as powers of $2$ and take their exponents in
`Z/4`. Modulo 2, the binary square space has rank 185 in
the 186-dimensional cycle space of each of the ten
circulants. Each has an odd cycle, so the only two classes
of exponent parity, up to affine coordinate changes at the
fibers, are all even and all odd. In the odd class write the
exponent on each forward edge as $1+2z_e$. The oriented
square equations then become binary linear equations for
$z_e$; the right hand side is half the signed sum of four
ones, taken modulo 2. These systems are inconsistent in
all ten cases. The remaining even exponents are the signs
$+1,-1$ and the binary rank applies again. Thus all affine
voltages on these quotients reduce to translations or to
reflections on every edge.

For the latter, every oriented edge acts by $x\mapsto -x+b_e$,
so a two-step path through $c$ has shift $b_{cb}-b_{ac}$.
Forest shifts can be made zero by translating the fiber
coordinates. As in the cyclic case, the shifts in any
five-path bundle sum to zero. Cases 3, 5, 7, 8 and 9 all have
six residual algebraic variables after these equations;
exhausting the $5^6$ assignments per case refutes them.
SAT refutes reflected cases 1, 2 and 4, and the follow-up
refutes case 6 (1,802,320 conflicts). The uncapped reflected
case 0 also returned UNSAT at 6,817,230 conflicts.
Combining with the cyclic results rules out all affine lifts
on nine of the ten quotient classes; only translations at
case 0 remain open among affine lifts. The unrestricted
permutation pilot for that case reached its budget without
a decision.
There are no higher-degree circulant candidates on 37
vertices: the degree is even and degree 14 already requires
at least $14\cdot13>5\cdot36$ nonreturning two-step walks
from each vertex.

`permutation185.py` also samples degree-preserving switches
from the ten circulants. It produced 29 distinct labeled
12-regular quotients of maximum codegree five whose triangle
counts vary by vertex, proving they are not circulants.
Four fail the cyclic saturated-pair equations and all 25
others were UNSAT in the cyclic model. Switch case 4 needed
the longer follow-up (896,582 conflicts). This is not a census
up to isomorphism and does not exhaust noncirculant bases.
