# Research log

## 2026-11-30 — EG1: cage contractions

- Opened the program at the noncubic high-girth reduction of Erdős #64.
- Searched 140 indexed Hamiltonian-edge contractions of two cubic cages.
  Every graph avoids lengths 3, 4, 5, 6, and 8 and has a 16-cycle.
  Lean checks the relevant cycle claims for the first Harries contraction.
- Retired the short-cycle cutoff. No Left to Solve step was proved or
  refuted by this bounded search.

Run `python3 programs/erdos-gyarfas/search_contractions.py` from the math
repo. From a Mathlib project, run
`lake env lean /path/to/math/programs/erdos-gyarfas/Contraction.lean`.
