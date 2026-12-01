# Left to Solve: ranked-step follow-up

Follow-up to the 17 steps ranked in [math PR #30](https://github.com/lnv-louis/math/pull/30),
excluding Erdős #142 and BSD as in that ranking.

| File | Result |
| --- | --- |
| [SCREENING.md](SCREENING.md) | Availability, competing PRs, and existing results for all 17 steps |
| [RESULTS.md](RESULTS.md) | A394410 odd-square multiplier exclusion; A073761 index-two proof, higher-index subcases, and bounded search |
| [GRAVEYARD.md](GRAVEYARD.md) | A394410 factor search and factorization limits; limits of the A073761 character argument |
| [search_a394410.py](search_a394410.py) | Reproduce the segmented GMP search |
| [search_a073761.c](search_a073761.c) | Reproduce the A073761 period search |
| [check_a073761_characters.py](check_a073761_characters.py) | Check the character identities numerically |
| [A073761Residues.lean](A073761Residues.lean) | Lean: `Equi` as remainders modulo ten |
| [A073761Reflection.lean](A073761Reflection.lean) | Lean: reflection and five remainder counts |
| [A394410Factors.lean](A394410Factors.lean) | Lean: reciprocal factor test and odd-square exclusion |
| [LOG.md](LOG.md) | Completed screening and checks |

The index-two and higher-index results are plain-math proofs, not
proofs of the full Lean step.
The A073761 search is finite and does not prove H2.
The bounded factor search does not establish primality. No Left to Solve
submission was made.
