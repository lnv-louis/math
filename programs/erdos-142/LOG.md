# Research log

## 2026-12-01 — Density bounds and the spectral implication

- Mapped the named quantitative leaves to their exact upstream hypotheses,
  and checked what the published OpenAI Lean theorem actually states.
- Derived the four stretched-exponential targets from the claimed
  preprint bound and the uniform reciprocal tail from the weaker Lean bound.
- Refuted spectral H4 with full intervals and zero frequency, on paper
  and in Lean. No Left to Solve submission.

From the pinned Formal Conjectures checkout, run
`lake env lean -DwarningAsError=true /path/to/math/programs/erdos-142/SpectralCounterexample.lean`.
The axiom print should list only `propext`, `Classical.choice`, and `Quot.sound`.
