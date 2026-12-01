# Frankl's union-closed sets conjecture

**Open.** Let `F` be a finite family of finite sets containing at least one
nonempty member, and suppose `X ∪ Y ∈ F` whenever `X, Y ∈ F`. Must there be
an element contained in at least half of the members of `F`?

The target is famous, has a substantial gap between known bounds and the
conjectured half, and admits exact finite experiments and Lean verification.
The [Left to Solve root](https://lefttosolve.com/api/problems/UnionClosed.union_closed)
lists related formal reductions. This program follows [pequalnp.com's program
model](https://pequalnp.com/pnp): keep active lines, verified results, and dead
approaches separate so that each can be picked up or ruled out by later work.

| File | Purpose |
| --- | --- |
| [LITERATURE.md](LITERATURE.md) | arXiv map and known baselines |
| [ATTACKS.md](ATTACKS.md) | Testable attack lines |
| [RESULTS.md](RESULTS.md) | Checked results and reproduction commands, including the [seven-profile certificate](RESULTS.md#f9--half-frequency-rigidity-through-seven-profiles) |
| [GRAVEYARD.md](GRAVEYARD.md) | What failed and the scope of the failure |
| [LOG.md](LOG.md) | Research record |

[F8](RESULTS.md#f8--closure-preserving-row-deletion) switches from trace
certificates to a structural reduction: how many rows must be deleted to
keep union closure without raising the peak frequency?
[F9](RESULTS.md#f9--half-frequency-rigidity-through-seven-profiles) extends
the equality-case census to seven profiles with a SAT proof.
[F10](RESULTS.md#f10--half-frequency-rigidity-through-eight-profiles)
reaches eight profiles with small-row lemmas and cube-and-conquer.
[F11](RESULTS.md#f11--pair-row-induction-and-small-row-covers) proves a
conditional induction step for pair rows and rigidity for small-row
covers, both without a profile bound.
[F12](RESULTS.md#f12--partial-nine-profile-sat-census) certifies part of
the nine-profile search, including the case with no nonempty row of size
at most four, but leaves the census open.
[F13](RESULTS.md#f13--tight-traces-and-three-more-nine-profile-cubes)
refutes three more cubes by a tight-trace lemma and counting, and records
why a lone three-point row
[cannot be subtracted](GRAVEYARD.md#f13--subtracting-a-lone-triple-row).
