# The $q=20$ two-order gap

Neither 21 nor 22 is a plane order by Bruck–Ryser. A
degree-19 witness at either 422 or 423 would therefore
disprove the corresponding unrestricted two-order forcing
implication. The checked bounds are

$$
18\le \mu(422),\mu(423)\le20.
$$

**Lower bounds.** Label the points of the order-23
orthogonal polarity graph lexicographically in the order
$(1,a,b),(0,1,b),(0,0,1)$, starting at zero. Delete the
union of the six polar lines with labels
`447,255,258,515,173,439` (including an absolute pole on
its own line before taking the union). The union has
131 points. Its complement is a 422-vertex witness of
minimum degree 18. Restore the largest deleted label
that is neither an absolute point nor one of the six
poles to get the 423-vertex witness. The verifier
reconstructs both graphs and checks all two-path counts
and every degree. This is not a degree-19 witness.

**Upper bounds.** Counting two-paths excludes minimum
degree 22. At minimum degree 21 the slack of one or two
forces 21-regularity, by the defect identity in
[structure.md](structure.md). At 423 this violates
handshaking. At 422, the defect graph is a perfect
matching with adjacency matrix $D$. The graph adjacency
matrix satisfies $A^2=20I+J-D$ and commutes with $D$.
On the two eigenspaces of $D$ perpendicular to the
all-ones vector, the adjacency eigenvalues are
$\pm\sqrt{19}$ and $\pm\sqrt{21}$, respectively. Trace zero
would give $21+a\sqrt{19}+b\sqrt{21}=0$ for integers
$a,b$, impossible by linear independence over $\mathbb Q$.

## Construction search and excluded classes

- **Polarity deletions and rewiring.** The spectral bound
  in [plane_forcing.md](plane_forcing.md) excludes
  degree 19 by pure deletion from order 25: for
  $N=422,423$ one has $26N+5(651-N)<19\cdot651$.
  It does not exclude rewirings or pure deletions from
  order 23. The direct deletion SAT pilots for degree 19
  on the order-23 host reached 250,000 conflicts at
  both targets without a decision. At degree 18, SAT
  found a second 423-vertex graph, of total deficit 168
  relative to 19, and left the 422 deletion instance
  undecided at 150,000 conflicts; the six-line certificate
  settles the latter existence independently.
  Greedy deletion followed by retained/removed-point
  exchanges gave degree-17 seeds of total deficit 79
  and 76 from the order-23 host, and degree-16 seeds of
  total deficit 291 and 280 from order 25. They seeded
  full-edge and four-cycle-free coordinated exchange
  runs with atomic best checkpoints. The six-line
  witnesses also seed coordinated exchange runs.
- **Lifts.** The orbit annealer searches arbitrary labeled
  cyclic voltage assignments without enforcing any
  circulant condition on the base. Six two-million-step
  pilots tried 2-sheet simple bases at 422 and 3- and
  9-sheet simple bases and 9- and 47-sheet multigraph
  bases at 423. They did not approach degree 19; the best
  minimum degree of the checked lift snapshots was 12,
  using 47 sheets. These pilots were loopless at the
  base. An inter-fiber parallel edge adds no new option
  in a 2-sheet lift: two distinct matchings give a
  $K_{2,2}$. At the other factorization of 422 (two
  fibers of size 211), a cyclic lift has internal
  degrees at most two since two noninverse Cayley steps
  give a parallelogram. The cross degree $k$ satisfies
  $k(k-1)\le210$ by the bipartite codegree count, so the
  total degree is at most 17. For the three-base-vertex
  loopless cyclic 141-lift at 423, a fiber with sizes
  $a,b$ of incident voltage sets has
  $a(a-1)+b(b-1)\le140$ by counting distinct two-step
  endpoints in that fiber. If $a+b\ge19$ the left side
  is at least $9\cdot8+10\cdot9>140$. Other
  noncirculant and multigraph bases remain open.
- **Nonabelian groups at the two target orders.** There
  are none at 423: the Sylow-47 group is normal and a
  Sylow-3 group acts trivially on it because its
  automorphism group has order 46. The unique
  nonabelian group at 422 is dihedral on 211 rotations.
  The following also excludes the natural twisted
  Cayley/Sidon model there. Take neighbor maps
  $x\mapsto s\tau(x)$, for an involutory automorphism
  $\tau$ and a set $S$ invariant under
  $s\mapsto\tau(s^{-1})$, with loops suppressed. On the
  dihedral group each such automorphism is the identity
  or conjugation by a reflection $h$: its action on a
  rotation generator has multiplier $u$ with $u^2=1$,
  and on a reflection it has offset $v$ with
  $(u+1)v=0$. In the latter case set $T=Sh$; it is
  inverse-closed and the neighbor maps are
  $x\mapsto txh$. A repeated nonidentity quotient
  $t^{-1}t'$ yields two shared neighbors of $x,dx$,
  where $d$ is that quotient. The four possible
  coincidences with an endpoint each forbid at most
  two choices of $x$, since a reflection centralizer
  has size two, so a genuine four-cycle remains.
  Thus the quotients must be distinct. For the identity
  twist this holds directly after discarding the
  identity mark. Two noninverse rotation marks would
  repeat a quotient, so there are at most two rotation
  marks (excluding identity); even if identity is
  retained in the nontrivial twist, it cannot coexist
  with a nonidentity inverse-closed rotation pair by
  the same quotient condition. The $b(b-1)$ quotients
  of distinct reflection marks are nonidentity rotations,
  giving $b\le15$ and total degree at most 17. This
  exclusion does not address other constructions or
  nonabelian hosts of other orders.

## Why adding at most two points per line cannot work

For $s=1$ let $r=2^{2a}$ and $q=r-2$. Start with the
[radial host](late_deficit.md), delete two radial lines
and retain just two points on a third. Except on the
three perpendicular rays or in the neighborhoods of the
two retained points, each surviving vertex loses exactly
three neighbors. Thus all but $O(q)$ lines have size
$q-1$. Deleting one line label and one point label to
retain $q^2+q+1$ of each cannot raise these sizes.
A plane of order $q+1$ or $q+2$ requires these short lines
to gain at least three or four incidences, respectively.

Even permitting more than two additions does not fix
completion in general. The matching switch from
[plane_embedding.md](plane_embedding.md) works already
with the two retained points at $s=1$: the checked
$q=14$ example has no weak embedding below order 24.
The separate multi-switch family is robust to dropping
one label on each side, checked at $q=31$ (required plane
order at least 54 in the tested trim). These are structural
obstructions to the proposed completion approach, not to
forcing the existence of a nearby plane on a genuine gap.
Each counterexample starts from a plane of order $q+1$
or $q+2$; the graph-to-existence implication remains open.

Run **python3 -B verify_gap20.py** for the six-line and
completion certificates. Pass the work directory as a
positional argument to check the main annealing and lift
snapshots as well.
