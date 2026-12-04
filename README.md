# math

A public working space for attacking open math problems — OEIS conjectures, competition problems, and other unsolved statements — with formal proofs (Lean 4 / Mathlib) and supporting computation.

Contributions welcome: if you solve or advance a problem, open a PR with the proof and a one-line entry in `log.yaml`.

## Layout

```
AGENTS.md                    rules for agents working in this repo
index.yaml                   map of domains, one line each
log.yaml                     one line per event
views.yaml                   strategy beliefs with confidence
domains/
  board/domain.yaml          public leaderboard facts
  tactics/domain.yaml        what works and what does not
programs/
  frankl/                    Frankl's union-closed sets conjecture
  sunflower/                 Erdős–Rado sunflower conjecture
  gillibert/                 Gillibert's fair traversal conjecture
  erdos-gyarfas/             Erdős–Gyárfás power-of-two cycle conjecture
  lts-step-followup/         Left to Solve screening and OEIS number-theory results
searches/
  left-to-solve/             Bounded counterexample searches and reproduction commands
```

Research programs use Markdown for public literature maps, attack lines, checked write-ups,
graveyards and research logs, alongside reproducible code and formal proofs.
The [Erdős–Gyárfás program](programs/erdos-gyarfas/README.md) studies power-of-two cycle lengths.
The [Left to Solve step follow-up](programs/lts-step-followup/README.md) records ranked-step
screening, a cyclotomic factor search, and a decimal-period special case.
The [Hamiltonian Cayley graph program](programs/lovasz/README.md) checks every connected Cayley
graph of order 144 and 162 for a Hamiltonian cycle (computer-assisted).
The [Herzog–Schönheim program](programs/herzog-schonheim/README.md) checks Erdős #274 for every
group of order at most 5000 (computer-assisted, two implementations).
The [Erdős #552 program](programs/erdos552/README.md) proves that vertex-transitive C4-free graphs
cannot reach minimum degree ⌊√N⌋−1 at infinitely many orders N (R3 conditional on CFSG and a preprint);
#552(ii) itself is open.

See [the Left to Solve counterexample sweep](searches/left-to-solve/README.md) for
completed bounded searches on OEIS and Erdős conjectures.

## Rules for the YAML ledger

- YAML, one fact per line, about 50 tokens per file. No prose notes.
- A domain is one folder with one `domain.yaml`. Add a file only if `domain.yaml` lists it under `files`.
- Delete what is no longer true. For `views.yaml`, mark an old belief `replaced: <date>` instead of deleting it.
- Never write tokens, keys or emails into this repo.
