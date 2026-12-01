# Research log

- 2026-11-30: Screened all 17 ranks in [PR #30](https://github.com/lnv-louis/math/pull/30);
  found the refiled A073761 H1 proof and the merged counterexample to the
  A399793 parent, which also refutes H2. See [SCREENING.md](SCREENING.md).
- 2026-11-30: Reproduced and extended the A394410 modular factor sweep.
  See [GRAVEYARD.md](GRAVEYARD.md) for the bound and sieve.
- 2026-11-30: Proved the A073761 index-two case on paper and checked the
  available Mathlib ingredients. See [RESULTS.md](RESULTS.md).
- 2026-12-01: Searched A073761 for higher-index counterexamples below `10^8`;
  none exist. Lean-checked the digit-to-remainder reduction. Found three
  candidates below `10^7` where uniformity modulo 5 holds but modulo 10 fails.
  See [RESULTS.md](RESULTS.md) and [GRAVEYARD.md](GRAVEYARD.md).
- 2026-12-01: Excluded subcases of indices three and four using the
  Euler factor at 2, Lean-checked the five-count criterion, and found one
  parity-only candidate below `10^7`. See [RESULTS.md](RESULTS.md#a073761-index-three-when-2-is-outside-the-subgroup).
- 2026-12-01: Lean-checked that mod-5 uniformity suffices when `2 ∈ ⟨10⟩`.
  A reproducible census of 150,142 such higher-index candidates below
  `2 × 10^8` found none equidistributed. See [RESULTS.md](RESULTS.md#a073761-when-2-is-a-power-of-10).
