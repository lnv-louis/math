# The sunflower conjecture

For each fixed petal count `k ≥ 3`, does there exist a constant
`C_k` such that every family of more than `C_k^n` distinct sets of size
`n` contains `k` members whose pairwise intersections are all equal?
The common intersection may be empty.

[Erdős Problem 20](https://www.erdosproblems.com/20) carries a $1,000 prize.
OpenAI's [fixed-base Lean proof](GRAVEYARD.md#s10--r1h2-is-already-proved-openais-fixedbaselean)
also settles the Left to Solve word-space step `R1.H2`.
This program studies the sharp exponential base, starting with three petals.
The [Left to Solve root](https://lefttosolve.com/api/problems/Erdos20.erdos_20)
lists formal reductions. The program follows [pequalnp.com](https://pequalnp.com/pnp)
in keeping literature, attack lines, results, and dead ends separate.

For three petals, the exact word maxima are `M(2) = 4` and `M(3) = 12`.
[Set-to-word lifting](RESULTS.md#s8--set-to-word-lifting-refutes-d--3-and-gives-base-at-least-10)
transfers the Abbott–Hanson–Sauer construction into words, proving a real base
lower bound of at least `√10 ≈ 3.1623` and refuting the sharp integer base
`D = 3` (`D ≥ 4`), formally checked in [Lift.lean](Lift.lean).
[The optimal bases coincide](RESULTS.md#s9--word-space-and-set-space-have-the-same-base):
improving the lower bound in either space is equivalent to improving it in the other.

| File | Purpose |
| --- | --- |
| [LITERATURE.md](LITERATURE.md) | arXiv map and known baselines |
| [ATTACKS.md](ATTACKS.md) | Testable attack lines |
| [RESULTS.md](RESULTS.md) | Checked write-up and reproduction commands |
| [GRAVEYARD.md](GRAVEYARD.md) | Retired attack lines and scope notes |
| [LOG.md](LOG.md) | Research record |
