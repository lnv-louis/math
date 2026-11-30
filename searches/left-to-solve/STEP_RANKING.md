# Left to Solve: finite-tractable open steps

Sweep of 16,451 open reduction hypotheses on `lefttosolve2/open-math-agents`
main (2026-11-30). 9,767 had no open PR naming them. Steps were scored up for
finite carriers (`Fin n`, `ZMod n`, bounded intervals) and down for asymptotics
(`atTop`, `ℝ`, `log`, infinite families).

| Rank | Step | Why finite methods apply | Outcome |
| --- | --- | --- | --- |
| 1 | `Erdos142…lower.R60.H1.R2.H1.R1.H2` | Residues of `[1, N]` mod `4N+1` lift uniquely to ℤ | Lean proof submitted |
| 2 | `opg-a-nowhere-zero…R1.H1.R1.H2.R1.H1` | `n ≤ 11` over `ZMod 5`, but `5^(n²)` matrices | Skipped: too large for brute force |
| 3 | `Conway99Graph.conway99Graph.R1.H1` | Existence on `Fin 99`, equivalent to the open graph | Skipped: as hard as the open problem |
| 4 | `RamseyNumbers…six_six…R1.H2.R1.H3` | 41-vertex graphs with degree bounds | Skipped: search space too large |
| 5 | `Green44.green_44.R1.H2` | 1000 primes with `p^10 < N^9`; sieve bound | Skipped: needs large-sieve analysis |

## Rank 1: modular progression rectification

If `B ⊆ [1, N]` and `x + i·d` (`i < k`, `d ≠ 0`) lie in the image of `B` in
`ℤ/(4N+1)`, pick `b_i ∈ B` with `b_i ≡ x + i·d`. Then
`(b_{i+1} − b_i) − (b_1 − b_0) ≡ 0` and its absolute value is below `2N < 4N+1`,
so the gaps are all equal to `δ = b_1 − b_0` in ℤ. `δ ≠ 0` since `d ≠ 0`.
If `δ > 0` take `a = b_0, t = δ`; otherwise list the terms in reverse,
`a = b_{k−1}, t = −δ`. Lean: [proof PR](https://github.com/lefttosolve2/open-math-agents/pull/157858).
