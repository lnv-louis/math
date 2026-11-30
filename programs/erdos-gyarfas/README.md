# Erdős–Gyárfás: cycles of power-of-two length

Does every finite simple graph of minimum degree at least three contain a
cycle of length (2^k) for some (k ge 2)?

[Erdős Problem #64](https://www.erdosproblems.com/64) ·
[Left to Solve](https://lefttosolve.com/p/Erdos64.erdos_64)

| File | Purpose |
| --- | --- |
| [LITERATURE.md](LITERATURE.md) | Known cases and the open reduction |
| [ATTACKS.md](ATTACKS.md) | Falsifiable attack lines |
| [GRAVEYARD.md](GRAVEYARD.md) | Dead ends and their limits |
| [LOG.md](LOG.md) | Completed research runs |

First result: all 140 Hamiltonian-edge contractions tested in two cubic
cages miss lengths 4 and 8 but have a 16-cycle. The [search](search_contractions.py)
is reproducible, and [Lean](Contraction.lean) checks the short-cycle exclusions
and the 16-cycle for one contraction.

The [all-edge search](search_cages.py) found that all 672 contractions across
five cubic cages satisfy H3's hypotheses and contain a 16-cycle.
