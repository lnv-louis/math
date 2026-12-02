# Exact cyclic edge-orbit constraints at the first two-order gap

The vertices are $(u,i)$ for a quotient vertex $u$ and
group element $i$. A variable $(u,v,r)$ chooses the
whole matching $(u,i)(v,i+r)$, when $u<v$. Several
shifts on the same pair are allowed. When $u=v$, an
orbit joins $(u,i)$ to $(u,i+r)$ for one nonzero shift
up to sign. This encodes every simple graph invariant
under simultaneous translations on the prescribed
fibers, including internal fiber edges. Internal
noninvolutory shifts contribute two to the degree,
whereas involutory shifts contribute one.

To exclude four-cycles, take one representative per
orbit of unordered pairs of distinct vertices. For
distinct fibers these are all $((u,0),(v,r))$ with
$u<v$; within a fiber use nonzero $r$ up to sign.
For each representative pair, at most one two-edge
path may be present. Distinct middle vertices are
distinct paths even if the edge-orbit supports agree.
The eager CNF makes each selected path imply an
indicator and enforces at-most-one on the indicators;
when two paths share an indicator it must be false.
The lazy solver instead forbids the union of the
supports of two paths whenever an incumbent realizes
both. Every such cut is valid independent of minimum
degree and any profile assumptions. A SAT answer
requires a separate full-graph check; UNSAT of a
partial set of cuts also excludes the tested family.

The primary order-423 search uses nine fibers of size
47. There can be at most one internal shift up to
sign: two different choices give a parallelogram. For
an unordered pair of different fibers, $m$ parallel
shifts contribute $m(m-1)$ ordered differences for
paths returning to a fiber. They must be distinct
and nonzero, so $m\le7$. The open model includes all
graphs with the prescribed cyclic action. Two smaller
models fix the multiplicities to two or three between
every pair, with either one vertical shift per fiber
or none. For those profiles a star of selected shifts
can be gauged to zero. A multiplicative relabeling of
$\mathbb Z_{47}$ fixes the vertical shift in fiber 0,
or one remaining nonzero shift on pair $(0,1)$ in the
loopless profile. No such star restriction is used in
the open model.

`orbit_sat_gap20.py --verify` exhaustively compares
the eager CNF and lazy cut criterion to the actual
small lifts; it includes involutory shifts, parallel
edges, internal edges and an elementary-abelian group.
Saved `*.cuts` files contain only global valid cuts,
not solver state. The first line identifies the action.
Reusing a file with the same orbit numbering skips
already-refuted candidates.

The open nine-fiber pilot stopped at its 2,200-candidate
cap with 1,672,390 four-cycle cuts. The vertical profile
stopped at its 2,500-candidate cap, and a replay rejected
5,000 additional candidates, leaving 1,839,105 cuts.
Neither search produced a witness or exhausted the SAT
model. The eager loopless profile builds 3,207,738
initial clauses; the reverse cyclic factorization
builds 702,086 initial lazy clauses before any paths
are examined. The primary measured bottleneck is not
encoding the action but excluding large numbers of
degree-feasible, four-cycle-containing incumbents.

## Packing before voltage assignment

Let $m_{uv}$ be the number of neighbors in fiber $v$
of one vertex in fiber $u$; $m_{uu}$ is zero or two
for the odd action, not the number of internal shifts.
The quotient master constrains $\sum_v m_{uv}\ge19$.
Two-step paths from a fixed point of $u$ have distinct
nonstarting endpoints when they return to $u$, and
distinct endpoints when they end in another fiber.
Consequently
\[
 \sum_w m_{uw}(m_{uw}-1)\le46,\qquad
 \sum_w m_{uw}m_{wv}\le47\quad(u\ne v).
\]
The master uses unary multiplicity thresholds, counting
binomial terms on the diagonal and products of thresholds
off it. Each selected master assignment becomes a cube
of exact multiplicities for a persistent shift solver.
The bidirectional cardinality link enforces the counts
under the cube assumptions. Lazy four-cycle cuts remain
valid across cubes and may be replayed from the earlier
unrestricted search.

All 16 open packing cubes reached their cap of 160
incumbents with no witness or resolved cube. Both fixed
profiles passed the quotient test; the vertical replay
rejected 3,200 additional incumbents and the loopless lazy
run rejected 2,200. Both stopped at candidate caps. Thus
the quotient relaxation cuts off impossible multiplicities
but does not remove the main shift-collision bottleneck.
The packing pilot is the construction cutoff at 422/423;
none of these runs proves a family exclusion.
