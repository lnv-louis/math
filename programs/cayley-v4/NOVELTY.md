# Novelty check 2: central G' ≅ Z2×Z2

Date: 2026-12-13 (UTC). Read-only search. Second pass after a first search on 2026-12-12 (about 85%).

**Verdict: NEW** (no earlier public claim of the theorem found). Small sub-cases are KNOWN (see table). "New" does not mean "proved"; the proof is in PROOF.md.

## 1. Claim checked
Source: v4central/PROOF.md, Theorem A (copied verbatim):
"Let G be a finite group with G' ≅ Z2 × Z2 and G' ≤ Z(G). Then every connected Cayley graph Cay(G; S) has a Hamiltonian cycle."

Parts:
- A1: G a 2-group.
- A2: |G| = 32p (P of order 32 times Z_p).
- A3: |G| = 192 (lnv-louis/math #104; ours, not prior art).
- A4: the general theorem (every P with P' ≅ V4 central, times any abelian odd part).
- B: Theorem B (non-tight generating sets). Paper only.

Note: P' ≅ V4 forces d(P) ≥ 3, so |P| ≥ 32. A 2-generated class-2 group has cyclic P'.

## 2. Claim table
| Part | Earliest prior public claim | Status |
|---|---|---|
| A1 2-groups | Witte, "Cayley digraphs of prime-power order are hamiltonian", JCTB 1986 | KNOWN |
| A2 order 32p | Morris–Wilk, "Cayley graphs of order kp are hamiltonian for k < 48", 2020 (k = 32) | KNOWN |
| A3 order 192 | none outside our repo | ours |
| A4 general | none found | NEW |
| B non-tight | none found | NEW (as a step) |

## 3. Timeline (UTC)
- 1985 Keating–Witte: G' cyclic p-group.
- 1986 Witte: p-groups.
- 2014 Ghaderpour–Morris (arXiv:1111.6216): nilpotent, G' cyclic.
- 2018 Morris (arXiv:1703.06377): |G'| = 2p, p odd.
- 2020 Morris–Wilk: order kp, k < 48.
- 2024 Fallahpour–Salarian survey (Global Anal. Discrete Math. 8(1)): lists G' cases: abelian, cyclic prime-power, nilpotent with cyclic G', |G'| = 2p. No V4 case.
- 2025 Abedi–Morris–Rezaee–Salarian, order 8pq (arXiv:2304.03348). Order 8pq cannot have P' ≅ V4.
- 2026-07 arXiv:2607.14440 order pqrs (squarefree; not relevant).
- 2026-11 arXiv:2611.13415 VT graphs of prime-power order (covers only A1).
- 2026-12-01 16:21–17:55 555tery/quandle-orbit-series #103 (Lovász thread): lifting criteria, incl. "folded lift over an elementary abelian 2-group" layer action. Technique only. No claim about G' ≅ V4.
- 2026-12-13 00:59 first full draft of PROOF.md (ours).

## 4. Three closest works
1. Morris, arXiv:1703.06377 (2017; ADAM 2018). |G'| = 2p, p odd ⇒ Hamiltonian. Relation: overlapping, different order of G'. Does not cover |G'| = 4.
2. Ghaderpour–Morris, arXiv:1111.6216 (2011; AMC 2014). G nilpotent, G' cyclic ⇒ Hamiltonian. Relation: overlapping. Our G is nilpotent but G' is non-cyclic.
3. Witte 1986 + Morris–Wilk 2020. p-groups; orders kp, k < 48. Relation: weaker, cover A1 and A2 only.
Runner-up: 555tery #103 (2026-12-01). Folded-lift sufficient condition for layers ≅ F_2^r. Overlapping technique, no theorem on our class. Cite only if our proof uses a similar folding.

## 5. What is new in ours
Removes "G' cyclic" from Ghaderpour–Morris and "p odd" from Morris 2p, for the case G' ≅ V4 central. Limits: paper proof only. §5 tight case is checked abstractly (P4 done, P3 pending). Computer checks are in TESTS.md. No Lean. Remark C says the tight case is empty for |G| < 2592 and for 2-groups.

## 6. Confidence
- A4 no prior claim: **87%** (was 85%). Citation trails of both key papers closed in two databases; arXiv abstract search clean; 2024 survey clean. Held below 90% because the 2019 survey and Kutnar–Marušič text were not read.
- A1, A2 known: 99%.
- B no prior claim: 87%.

## Channels searched (read by me)
- OpenAlex citers of 1111.6216 (26), 1703.06377 (13), 1205.0087 (17): none on non-cyclic G'.
- Semantic Scholar citers of 1111.6216 (27, same set). 1703.06377 hit 429.
- OpenAlex keyword: hamiltonian+cayley+commutator 2023–2026 (6); hamiltonian+cayley 2023–2026 (all 154 titles paged and scanned); variants "derived subgroup", "class 2", "elementary abelian" (0 each).
- arXiv API (after cooldown), complete result sets: abs "commutator subgroup" AND hamiltonian (12 total, all 1997–2024 known papers or symplectic noise); Cayley AND hamilton* AND (nilpotent | class two | elementary abelian | derived subgroup | Klein) (11 total, none relevant). WebSearch site:arxiv.org for the same: nothing new.
- Other 2026 arXiv items checked by abstract: 2611.13415 (VT graphs of prime-power order; covers A1 only), 2607.14440 (order pqrs, squarefree), 2412.08105 (Lehner–Maghsoudi–Miraftab, Aut has commutator Z_p).
- Morris graph-theory publication list (deductivepress.ca/dmorris/graphtheory) and unpublished list: no V4 item.
- 2024 survey full text: no V4 case.
- Lethbridge theses: Maghsoudi MSc 2020 (order 6pq) only; irrelevant.
- GitHub issues: 11 searches, about 20 gh calls in all, no errors. Some lists were truncated at 30 (e.g. 30 of 66 for "Cayley hamiltonian commutator"; 9 of 72 shown for solved-conjectures); the shown items were ranked first and the tail was not read.
- 555tery #103: body and all 10 comments; sections "Mixed-order cycle-lift", "Folded lift (elementary abelian 2-group)", "Coprime-port repair", "Odd-factor arithmetic" read in full. All are conditional lifting criteria for VT graphs with stated hypotheses (semiregular N, quotient Hamilton cycle/path, rank conditions). None states Hamiltonicity for groups with G' ≅ V4, and none is combined with Witte for P × odd abelian. 555tery #98: 37 comments since 2026-12-02 grepped; no commutator or V4 content.
- 1337isnot1337/solved-conjectures #404 and #2007 (created 2026-12-13 00:34, an audit of long-cycle results): bodies and all comments; no G' content.
- GitHub repos: 2 searches, 0 hits.

## Not verified
- Semantic Scholar citers of 1703.06377 (429); OpenAlex list used.
- 2019 survey (Discrete Math. Algorithms Appl., doi 10.1142/s1793830919300029): abstract only, no open access.
- Kutnar–Marušič 2009 survey and Pak–Radoičić 2009 not read. Both predate 2011; any V4 result in them would appear in the 2025 order-8pq paper's list of known G' theorems (Thm 2.4), which has none.
- Witte–Gallian 1984 survey not read (predates all of this).
- Google Scholar, MathOverflow, Left to Solve, Palomar not searched this pass.
- Abstracts of 2603.08675, 2606.09742, 2609.38135 known only from search snippets (density / long-cycle results; not structural G' results).
- 555tery #103 sections other than the four named above were read by grep only.
