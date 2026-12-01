# Research log

## 2026-11-30 — F1, fixed-row pairing

- Established the structural and entropy baselines and located the Left to
  Solve residual step with a triple.
- Enumerated labeled separating full-support families on at most five
  points with no singleton or two-element member. Found a minimal 11-row
  obstruction in the search, identified its five-cycle structure, and
  checked the certificate and its local characterization in Lean.
- Archived F1; the witness admits the more flexible inclusion matching in
  F2. The new lemmas are not complete solutions to catalogued steps.

## 2026-11-30 — F2, inclusion matching

- Archived F2: unions of cycle edges produce a four-to-three Hall obstruction
  at every point. Lean checks the 16-row five-point certificate. The five-point
  census also refutes the maximum-frequency variant when F2 itself succeeds.

## 2026-11-30 — F3, global-coupling gain

- Archived F3: formalized three obstructions in `GlobalCoupling.lean` (general
  `N` and `n`, zero `sorry`, standard axioms only): (1) any coupling gain
  `H(ν) − H(ν₀)` is bounded above by the independent gap `ln N − H(ν₀)`,
  (2) chains `C_N` have `r(A_k) = 2k + 1` and `ln N − H(ν₀) < ln 2`, giving
  `(H(ν) − H(ν₀)) / ln N < ln 2 / ln N → 0`, and (3) Boolean cubes `P(Fin n)`
  (`p = 1/2`) have `r(S) = 3^|S|` and `V = (n/16)(ln 3)²`, making Jiang's
  `V / (16 ln² N)` boost decay as `O(1/n)`.
- Verified `H(ν₀) < H(ν_*) < ln N` across all 4,943 union-closed families with
  `N ≥ 2` on `n = 4` and measured the `P([n]) + C_K` upper envelope for
  frequency-dependent gaps. None of the new lemmas solves a catalogued Left to
  Solve step; next line is F4.

## 2026-11-30 — F4, size-moment entropy gap

- Proved and checked a conditional normalized independent-union entropy
  gap, and combined it with the Chase–Lovett inequality for a frequency
  bound of about `0.440888` under the one-point moment hypothesis.
- Archived a barrier for unweighted linear size tests: the optimized
  certificate stays bounded even when the true gap grows logarithmically.
  The general low-frequency gap and the direct coupling route remain open.
- Checked the Frankl roots, their relevant reductions, and entropy-related
  Left to Solve entries. No catalogued statement matches this partial result;
  the already-solved Yu variant and the open `C6a ≥ 1/2` step are different.

## 2026-11-30 — F4, fiber-corrected trace certificate

- Proved and checked a trace inequality whose cost for a large fiber is
  its union-law mass times its log size. Dense injective traces give a
  logarithmic gap without a size moment or Reimer's inequality.
- The trace test recovers the exact gap on the repeated cube and the
  limiting normalized gap on the separating cube-plus-chain family.
  Verified partition and marginal identities for 79,344 family/trace pairs.
- No catalogued Frankl reduction is the trace inequality. The general
  low-frequency gap remains open.

## 2026-11-30 — F4, sparse and non-injective traces

- Checked the exact-support correction and a product-moment criterion for
  a `0.038 ln N` gap without density or injectivity. Repeated-axis cube
  traces exhibit exponential sparsity and large fibers at half frequency.
- The criterion does not solve a catalogued Frankl reduction or establish a
  gap for every low-frequency family.

## 2026-11-30 — F4, existence of good traces

- The top row and the marginal bound give a Lean-checked size window.
  All 52 half-frequency families in the four-coordinate census are
  block cubes and admit good traces.
- Large chains rule out a local-only existence claim. Universal
  existence under the global cap would imply the frequency bound
  `1 − (481/500)φ ≈ 0.4054513`; it remains open.

## 2026-11-30 — F5, half-frequency rigidity

- A pruned exact census through six occurrence profiles found only block
  cubes at or below half frequency. A full five-coordinate census independently
  checked the low-frequency classification there and recorded the sizewise
  optima. These are computational checks, not Lean proofs.

## 2026-11-30 — F6, trace dominance

- Surveyed the 2026 constant improvements: pointwise reductions stop near
  `0.38289`, so new progress needs exact union closure.
- Showed from Boppana that the F4 trace certificate can beat input
  subadditivity only through lighter union-law fibers. Constant-fiber traces
  are killed. Lean checks the reduction with Boppana as a hypothesis.

## 2026-11-30 — F7, trace-measurable certificates

- Weighted Gibbs and Chase–Lovett on the trace extend F6's lighter-fiber
  obstruction to arbitrary trace scores, including both sparse F4 tests.
  Lean checks the Gibbs bound and the implication.
- The four-point census checks all three F4 bounds. No lighter-fiber
  example was found there or in the larger random and structured samples.

## 2026-12-01 — F8, closure-preserving row deletion

- Truncated cubes rule out small nonworsening deletions even arbitrarily
  close to half. Lean checks the missing-point lemma and an exponential
  lower bound; a cube edge count raises the paper bound to a quarter
  asymptotically. Exhaustive widths four and five need 3 and 12 deletions.

## 2026-12-01 — F9, seven-profile rigidity

- Replaced trace certificates with a finite search against the equality
  case. A DRAT-checked SAT proof shows that every half-frequency family
  with at most seven profiles is a block cube. Lean checks the block-cube
  facts and the empty-row reduction.
- Direct enumeration does not scale to seven profiles. The same SAT
  encoding did not finish at eight points in 16 minutes.

## 2026-12-01 — F10, eight-profile rigidity

- Lean proves that singleton rows reduce the census by one point and that
  pair rows make `Y ↦ Y \ {a, b}` stay in the family.
- These clauses and an 85-cube split give a DRAT-checked proof at eight
  points. Families with no rows below size three carry the cost.
- More lex-leader clauses slowed the solver; the bottleneck is counting.

## 2026-12-01 — F11, pair-row induction

- Lean proves the pair-slice count identity, the one-profile induction
  step when either slice stays at most half, and the crossed overload
  obstruction when neither does.
- Lean proves rigidity when singleton and pair rows cover the profile
  quotient. Endpoint balance alone cannot choose a good slice.

## 2026-12-01 — F12, partial nine-profile SAT census

- Encoded the F10/F11 reductions, including a strict outside overload
  in each endpoint-avoiding slice of every present pair.
- Split by the first pair, triple, or quadruple row. The initial
  eight-worker run verified 45 of 247 cubes in 150 minutes.
- A 75-minute sweep with a 300-second solve cap added 27 verified cubes.
  Across both runs, 102 solves timed out, three proof checks timed out,
  and 70 cubes were not attempted.
- The case with no nonempty row of size at most four is certified.
  Triple cubes were the hardest; no model was found and nine profiles
  remain open.

## 2026-12-01 — F13, tight traces at nine profiles

- Lean proves the tight-trace step: with nonnegative weights on points at
  most half, trace families of nonnegative value all have value zero.
- Scripts refute `c120`, `c141`, and `c176` by propagation, the
  half-frequency count, and one five-point certificate. Two independent
  implementations agree; these are not DRAT or Lean certificates.
- No triple cube is removed. A lone triple row has no weight
  certificate, and a 35-row witness shows it cannot be subtracted from
  local hypotheses. 172 cubes remain.
