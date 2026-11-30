# The sunflower conjecture

For each fixed petal count `k ≥ 3`, does there exist a constant
`C_k` such that every family of more than `C_k^n` distinct sets of size
`n` contains `k` members whose pairwise intersections are all equal?
The common intersection may be empty.

[Erdős Problem 20](https://www.erdosproblems.com/20) carries a $1,000 prize.
OpenAI has published [a fixed-base Lean proof](LITERATURE.md#upper-bounds).
The sharp word-space base remains a separate question: this program studies
whether `D = r` suffices, starting with three petals.
The [Left to Solve root](https://lefttosolve.com/api/problems/Erdos20.erdos_20)
lists formal reductions. The program follows [pequalnp.com](https://pequalnp.com/pnp)
in keeping literature, attack lines, results, and dead ends separate.

| File | Purpose |
| --- | --- |
| [LITERATURE.md](LITERATURE.md) | arXiv map and known baselines |
| [ATTACKS.md](ATTACKS.md) | Testable attack lines |
| [RESULTS.md](RESULTS.md) | Checked write-up and reproduction commands |
| [GRAVEYARD.md](GRAVEYARD.md) | Retired attack lines and scope notes |
| [LOG.md](LOG.md) | Research record |
