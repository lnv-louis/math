# Research log

## 2026-11-30 — S1, strict spread

- Exhausted widths 1–3 on seven points and checked larger explicit seeds.
- A doubled substitution gives 20,000 width-nine members with
  `σ > 3`; Lean checks the seed and the numerical spread bounds.
  See [S1](RESULTS.md#s1--the-three-petal-spread-constant-must-be-at-least-four).

## 2026-11-30 — S2 retired, S3 done

- `σ ≤ |G|^(1/m)` and `g(5) ≤ 10·g(4) ≤ 830` rule out `σ > 4` at widths 4–5.
  See [GRAVEYARD.md](GRAVEYARD.md).
- Cap sets give `D ≥ 3` at `r = 3`; a 28-word family in `[4]^3` gives
  `D ≥ 4` at `r = 4`. Lean checks both. See
  [S3](RESULTS.md#s3--the-word-space-constant-must-be-at-least-r-for-r--3-4).

## 2026-11-30 — S4 done

- A three-coordinate construction forces `D ≥ r` for every `r ≥ 3`;
  it has 29 words at `r = 4`. See
  [S4](RESULTS.md#s4--the-word-space-constant-must-be-at-least-r-for-every-r--3).

## 2026-11-30 — S5 partial

- Exact traces give `|W| ≤ 72` (or 68 using the published intersecting
  bound) at `r = 3, n = 4`, so any counterexample to `D = 3` needs width
  at least five. A bounded width-five search found none; a three-star
  cover induction fails. See [S5](RESULTS.md#s5--no-three-petal-counterexample-through-length-four).

## 2026-11-30 — S6 done

- A length-five 3-free family has at most 241 words over any alphabet.
  Cross-intersection improves the exact trace bounds; two finite checks
  use only the Python standard library. See
  [S6](RESULTS.md#s6--no-three-petal-counterexample-at-length-five).

## 2026-11-30 — S7, small maxima and products

- Confirmed `M(2) = 4` and `M(3) = 12`. Lean checks the 12-word
  witness and closure under concatenation. Search found at least 27 and
  72 words at widths four and five. [Result](RESULTS.md#s7--exact-small-maxima-and-product-lower-bounds).
- The rainbow transfer is one-way for the sharp base, and products rule
  out a uniform `I_n ≤ C·2^n` bound.
  [Graveyard](GRAVEYARD.md#s7--general-d--3-implies-the-three-petal-sunflower-conjecture).

## 2026-11-30 — S8 done

- Formalized set-to-word lifting and iterated Abbott–Hanson–Sauer
  self-substitution in [Lift.lean](Lift.lean), refuting `D = 3` (`D ≥ 4`)
  and raising the proved three-petal word-space base to `√10 ≈ 3.1623`.
  [Result](RESULTS.md#s8--set-to-word-lifting-refutes-d--3-and-gives-base-at-least-10).
- Recorded small-width word and uniform-set local search plateaus in
  [Graveyard](GRAVEYARD.md#s8--small-width-local-search-plateaus-in-word-and-set-space).

## 2026-11-30 — S9 done

- Checked the word-to-set transfer for every petal count in
  [Equiv.lean](Equiv.lean). Together with S8 it gives
  [equality of the bases](RESULTS.md#s9--word-space-and-set-space-have-the-same-base).
- Proved ten is optimal for intersecting width-three seeds and recorded
  [bounded searches at widths four and five](GRAVEYARD.md#s9--intersecting-seeds-for-substitution).

## 2026-11-30 — S10

- OpenAI's fixed-base word theorem is exactly `R1.H2`; the step is
  reported solved elsewhere. [Graveyard](GRAVEYARD.md#s10--r1h2-is-already-proved-openais-fixedbaselean).

## 2026-11-30 — S11

- No improvement over `√10` from bounded orbit-union searches at widths
  five and six or mixed substitutions of known seeds. Recorded the
  300-member width-six intersecting construction, its maximality under
  single-set additions, and per-instance solver bounds in the
  [graveyard](GRAVEYARD.md#s11--orbit-unions-and-mixed-substitution).

## 2026-12-01 — S12

- Cross-intersection between exact trace classes gives support-free upper
  bounds of 76 for 2-intersecting width-five families and 132 for
  3-intersecting width-six families. [Proof](RESULTS.md#s12--upper-bounds-for-highly-intersecting-seeds).
  No improvement over `√10` or exclusion of the general seed targets;
  [independent trace caps fail](GRAVEYARD.md#s12--independent-trace-caps-do-not-exclude-the-seed-targets).

## 2026-12-01 — S13

- Larger-support neighbourhood search and finite-plane pools did not beat
  `√10`. Lean checks that a new set is disjoint from at least ten members
  of the width-six triangle seed. [Graveyard](GRAVEYARD.md#s13--neighbourhood-search-and-finite-plane-seeds).
