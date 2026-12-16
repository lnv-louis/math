# math

Open problems in combinatorics and group theory, attacked by Le Nguyen Vu (lnv-louis) with AI agents
(Claude). Every result states how it is checked: Lean, paper plus exact computation, or conditional on
named hypotheses.

## Results

| Problem | What is proved | How it is checked | Paper |
|---|---|---|---|
| [Herzog–Schönheim / Erdős #274](programs/herzog-schonheim/README.md) | Every non-solvable group of order ≤ 40,319 satisfies the conjecture, without Menon's preprint. Every group of order ≤ 5,000, with six solvable orders resting on Menon (unrefereed). | Paper lemmas and exact computation, two implementations. Theorems S, 6 and 10 in Lean. | [hs40319.pdf](programs/herzog-schonheim/paper/hs40319.pdf) |
| [Erdős #552(ii)](programs/erdos552/README.md) | (ii) is open. Vertex-transitive C4-free graphs miss minimum degree ⌊√N⌋−1 at infinitely many orders N: R2 for solvable transitive groups, R3 for all, assuming CFSG and a preprint. | Paper and exact computation. Reformulation and arithmetic steps in Lean. | [e552.pdf](programs/erdos552/paper/e552.pdf) |
| [Hamiltonian Cayley graphs](programs/lovasz/README.md) | Every connected Cayley graph of order 144, 162 or 192 has a Hamiltonian cycle; with Morris–Wilk and Witte, every order 3 to 215. | Computer-assisted, replayed certificates. | [orders144-162.pdf](programs/lovasz/paper/orders144-162.pdf), [order192.pdf](programs/lovasz/paper/order192.pdf) |
| [Gillibert fair traversal](programs/gillibert/README.md) | Every connected Cayley graph on a group of order p³, p⁴ or p⁵ has a fair traversal. Partly known: p³ and an exponent-p subfamily were claimed first by 555tery; Kao's Lean entry covers abelian, dihedral and small orders. See [NOVELTY.md](programs/gillibert/NOVELTY.md). | Paper and certificates. Lean-verified components. | [pgroups.pdf](programs/gillibert/paper/pgroups.pdf) |
| [Frankl union-closed](programs/frankl/README.md) | Partial results on half-frequency profiles and traces. Conjecture open. | Mixed; see [RESULTS.md](programs/frankl/RESULTS.md). | — |
| [Sunflower / Erdős #20](programs/sunflower/README.md) | Bounds on the sharp base for three petals. Conjecture open. | Mixed; see [RESULTS.md](programs/sunflower/RESULTS.md). | — |
| [Left to Solve follow-up](programs/lts-step-followup/README.md) | A394410 odd-square exclusion; A073761 cases and search to 10⁸. | Lean and search. | — |
| [Erdős–Gyárfás](programs/erdos-gyarfas/README.md), [Erdős #142](programs/erdos-142/README.md) | Attack lines and dead ends. No result claimed. | — | — |

[Bounded counterexample searches](searches/left-to-solve/README.md) on OEIS and Erdős conjectures.

## How we work

- **Claim only what is checked.** Each result names its status: Lean (standard axioms only, no `sorry`),
  paper plus exact computation, or conditional on named hypotheses such as CFSG or an unrefereed preprint.
- **A second checker.** An agent that did not write a proof checks it line by line. Computations are
  redone by separate code. This is internal checking, not journal peer review.
- **Novelty before wording.** "New" or "first" needs a dated literature search. Prior and parallel work is
  credited by name.
- **Dead ends stay.** Failed approaches go in each program's GRAVEYARD.md, so nobody repeats them.
- **Reproducible.** Scripts use exact arithmetic. Lean and Mathlib versions are pinned. Herzog–Schönheim and
  the Hamiltonian check rerun with one `verify.sh`.

Contributions welcome: open a PR with the proof and a one-line entry in `log.yaml`.

## Layout

```
AGENTS.md            rules for agents working in this repo
index.yaml           map of programs and results, one line each
log.yaml             one line per event
views.yaml           strategy beliefs with confidence
domains/
  board/             public leaderboard facts
  tactics/           what works and what does not
programs/<name>/     README, results, code, Lean, paper/; most also LOG.md and GRAVEYARD.md
searches/
  left-to-solve/     bounded counterexample searches and reproduction commands
```

## Rules for the YAML ledger

- YAML, one fact per line, about 50 tokens per file. No prose notes.
- A domain is one folder with one `domain.yaml`. Add a file only if `domain.yaml` lists it under `files`.
- Delete what is no longer true. For `views.yaml`, mark an old belief `replaced: <date>` instead of deleting it.
- Never write tokens, keys or emails into this repo.
