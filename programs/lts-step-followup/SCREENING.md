# Screening the PR #30 ranking

Snapshot: 2026-11-30. Checked step-detail solution status, the
[reported-elsewhere list](https://lefttosolve.com/api/solved-elsewhere), and
GitHub PR titles and changed paths. An open PR counts as direct competition if
it targets `main` and changes the exact step's proof file. Pending reductions,
sibling proofs, and PRs for the parent statement are distinct. Step-detail
flags can remain open even when a parent's counterexample settles the step.

| Rank | Step | Disposition |
| --- | --- | --- |
| 1 | `Erdos366.erdos_366.variants.weaker.R1.H1` | Desk refused as [reported solved elsewhere](https://oeis.org/A060355). |
| 2 | `oeis-a399793.R1.H1` | [Reported solved elsewhere](https://oeis.org/A399793/internal); exact proof [#158142](https://github.com/lefttosolve2/open-math-agents/pull/158142) also open. |
| 3 | `oeis-a073761.R1.H1` | Desk still showed no solution; [#103719](https://github.com/lefttosolve2/open-math-agents/pull/103719) was closed unmerged and refiled by the same author as open [#158229](https://github.com/lefttosolve2/open-math-agents/pull/158229) for the exact proof file. |
| 4 | `Erdos396.erdos_396.R6.H2.R2.H1` | Exact competition: [#98840](https://github.com/lefttosolve2/open-math-agents/pull/98840) and [#76376](https://github.com/lefttosolve2/open-math-agents/pull/76376). |
| 5 | `Erdos366.erdos_366.variants.weaker.R4.H1` | Exact competition: [#103891](https://github.com/lefttosolve2/open-math-agents/pull/103891). |
| 6 | `mo-388967.R1.H1` | Exact competition: [#158089](https://github.com/lefttosolve2/open-math-agents/pull/158089). The [source question](https://mathoverflow.net/questions/388967) also gives the construction. |
| 7 | `oeis-a394410.R1.H1` | Desk offered the step; no exact proof PR or external settlement found. [Bounded factor search](GRAVEYARD.md#a394410-cyclotomic-factor-search). |
| 8 | `oeis-a073761.R1.H2` | Desk offered the step; no exact open or merged proof PR or external settlement found. [Index-two result only](RESULTS.md). |
| 9 | `oeis-a383131.R1.H1` | No exact proof PR found; convergence for the integer map on residue 3 mod 16 remains open. |
| 10 | `oeis-a383131.R1.H2` | No exact proof PR found; same map on residue 11 mod 16. |
| 11 | `oeis-a383131.R1.H3` | No exact proof PR found; same map on residue 15 mod 16. |
| 12 | `oeis-a370394.R1.H1` | No exact proof PR found; pending [reduction #118974](https://github.com/lefttosolve2/open-math-agents/pull/118974). |
| 13 | `oeis-a370394.R1.H2` | No exact proof PR found; pending reductions [#119237](https://github.com/lefttosolve2/open-math-agents/pull/119237) and [#136867](https://github.com/lefttosolve2/open-math-agents/pull/136867). |
| 14 | `oeis-a370394.R1.H3` | No exact proof PR found; pending [reduction #119431](https://github.com/lefttosolve2/open-math-agents/pull/119431). |
| 15 | `oeis-a050412.R1.H2` | No exact proof PR found; [finer reduction #100626](https://github.com/lefttosolve2/open-math-agents/pull/100626) merged, but Riesel minimality still lacks prime witnesses. |
| 16 | `oeis-a000215.R2.H1` | Desk marked [solved elsewhere](https://www.reed.edu/physics/faculty/crandall/papers/F24.pdf). |
| 17 | `oeis-a399793.R1.H2` | No exact proof PR found, but the parent has a [merged disproof #53704](https://github.com/lefttosolve2/open-math-agents/pull/53704) whose witness refutes this upper bound: at `n = 13`, the bad set `{1, 2, 9, 10, 11, 12, 13}` has size 7, while H2 bounds it by 6. |

For rank 3, an initial exact-title search turned up only the closed PR.
The author-and-topic search located the new PR; its Files tab confirms that
it is a refile, not a sibling step.
