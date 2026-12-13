# Rechecks (two non-author agent rounds)

Each round was done by an AI agent that did not write the proof, working from PROOF.md and the source papers. "Rechecked" is not peer review.

| round | date | verdict | finding | fix |
|---|---|---|---|---|
| 1 | 2026-12-13 | PASS-WITH-FIXES | F1 Lemma 2.1(3) false for subgroups H < G | restricted to H = G |
| 1 | | | F2 irredundance mod N of a subset B not stated | Lemma 2.1(3') added |
| 1 | | | F3 Prop 5.1 needs m_j ≥ 2 at every level | stated with reason |
| 1 | | | F4 Lemma 3.4 count of new label | 2(m−1) ≥ 2 stated |
| 1 | | | F5–F8 wording nits | applied |
| 1 | | | F9 tight case not run in a group | run: 162/162 at order 2592, 54/54 at 7776 (TESTS.md §2b) |
| 2 | 2026-12-13 | PASS-WITH-FIXES | R1 Lemma 3.4 lacks σ̃ ∉ H | hypothesis added |
| 2 | | | R2 Remark C uses |P| ≥ 32 without proof | |P| = |V||Φ(P)| ≥ 8|P'| added; bound sharp |
| 2 | | | R3–R6 nits (translate wording, Lemma 2.2 hypothesis, duplicate sentence, conjugation in [M] Lem 2.6) | applied |
| 2 | | | R7 record its own Python end-to-end runs | noted below |

Round 2 also checked, with its own code: Lemma 5.2 exhaustively for d = 3, 4 (d = 5 on 2.1M sets), the §4 Step 2 case split over all commutator patterns on up to 5 generators, and 41 end-to-end tight-case runs at orders 2592 and 7776. Neither round machine-checked the Ghaderpour–Morris base cycle for |B| ≥ 3; the GAP runs build such bases by search.
