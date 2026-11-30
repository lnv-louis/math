# Left to Solve: finite-step follow-up

Screened reduction hypotheses outside Erdős #142 and BSD on 2026-11-30.
The candidate list is a shortlist, not a census. The step detail's solution
field is separate from the desk's solved-elsewhere gate; a null solution is
not sufficient. Checked the reduction definitions and searched open PR
titles for the full step IDs, then checked changed paths for title hits.
Topic and ID searches in OpenAI/math's contents and relevant Lean subtrees
did not locate exact formal proofs for the targets investigated below.
This is not an exhaustive literature search.

## Shortlist, ranked by settlement route

| Rank | Step | Route / blocker | Competition or availability |
| --- | --- | --- | --- |
| 1 | `Erdos366.erdos_366.variants.weaker.R1.H1` | Exhaust all 3-full numbers through 100001; the requested pair does not exist in range. | No exact proof PR; desk already marked solved elsewhere. |
| 2 | `oeis-a399793.R1.H1` | Take even integers whose half-sum is odd; every signed sum is 2 mod 4. | No exact proof PR; desk already marked solved elsewhere; see [OEIS constructions](https://oeis.org/A399793). |
| 3 | `oeis-a073761.R1.H1` | Full period means every nonzero residue appears, so the ten digit bins have equal size. | Exact proof PR [#103719](https://github.com/lefttosolve2/open-math-agents/pull/103719). |
| 4 | `Erdos396.erdos_396.R6.H2.R2.H1` | Kummer's theorem: doubling has a carry iff some base-p digit is at least p/2. | Exact proof PRs [#98840](https://github.com/lefttosolve2/open-math-agents/pull/98840), [#76376](https://github.com/lefttosolve2/open-math-agents/pull/76376). |
| 5 | `Erdos366.erdos_366.variants.weaker.R4.H1` | Split prime divisors according to whether they divide A; otherwise 2-fullness forces their squares into Y. | Exact proof PR [#103891](https://github.com/lefttosolve2/open-math-agents/pull/103891). |
| 6 | `mo-388967.R1.H1` | Vandermonde outer products give precisely the Hankel span. | No exact proof PR; the [source question](https://mathoverflow.net/questions/388967) already gives this construction. |
| 7 | `oeis-a394410.R1.H1` | A single fixed cyclotomic quotient; look for a modular factor, not a materialized integer. | No exact proof PR; searched below. |
| 8 | `oeis-a073761.R1.H2` | Search for a proper decimal period with an equal digit histogram. | No exact proof PR; searched below. |
| 9 | `oeis-a383131.R1.H1` | Search the integer map on residue 3 mod 16 for a cycle missing 1; descent would be stronger. | No exact proof PR. |
| 10 | `oeis-a383131.R1.H2` | Same map on residue 11 mod 16. | No exact proof PR. |
| 11 | `oeis-a383131.R1.H3` | Same map on residue 15 mod 16. | No exact proof PR. |
| 12 | `oeis-a370394.R1.H1` | Search the 5x+1/floor(x/3) map for failure to descend from residue 9 mod 54. | Reduction PR #118974, no exact proof PR found. |
| 13 | `oeis-a370394.R1.H2` | Same map on residue 27 mod 54. | Reduction PRs #136867 and #119237, no exact proof PR found. |
| 14 | `oeis-a370394.R1.H3` | Same map on residue 45 mod 54. | Reduction PR #119431, no exact proof PR found. |
| 15 | `oeis-a050412.R1.H2` | Bounded Riesel minimality, but each odd coefficient needs a prime witness; a merged finer reduction isolates 58 difficult coefficients. | No exact proof PR. |
| 16 | `oeis-a000215.R2.H1` | Two fixed Fermat numbers; known Pépin checks, but no small factor to certify. | No exact proof PR; desk already marked solved elsewhere. |
| 17 | `oeis-a399793.R1.H2` | Try a bad set above the bound on 13–563, not all n; naïve subset enumeration grows exponentially. | No exact proof PR; eventual equality is cited by OEIS, not a proof of the whole step. |

Several apparently open finite checks in the stale snapshot were already
merged, e.g. Erdős 414's orbit check on 201–1000 (#75923), the A229232
cycle check on 6–120 (#96536), and the Pollock check through 300 (#71171).

## Graveyard and bounded results

### Erdős #366: the first 100000 integers

The exact H1 asserts existence of positive n at most 100000 with both n
and n+1 3-full. Start with every integer from 1 through 100001 marked;
for each prime p, remove each multiple of p that is not a multiple
of p³. This leaves 129 integers, including 1; none are consecutive.
The desk refused the exact assignment as `reported_solved_elsewhere`;
in addition, the current checker accepts a proof but not a refutation
for a reduction hypothesis. This finite result does not settle the
unbounded Erdős #366 variant.

### A394410: modular factor search

The step tests the primality of Q = (p^p+1)/(p+1) for
`p = 10432944231518126190458416657023933731548823182242327927044209`,
computed from the recurrence at index 10. The merged reduction certifies
that p is prime. If q is a prime divisor of Q, q cannot divide p+1:
evaluating the alternating geometric sum at p ≡ −1 (mod q) gives
Q ≡ p (mod q), which is nonzero. The sum is odd, so q is odd.
Then p has order 2p modulo q: p^p ≡ −1 (mod q), and order 2
would force q | p+1. Thus q = 2kp+1.

Sieved indices k ≤ 1,000,000 against primes below 2000, then checked
`pow(p, p, 2*k*p+1) == 2*k*p` for each of the 147,430 survivors.
The sieve cannot remove a prime q because every candidate q exceeds
2000. No factor was found. A direct primality test or a certificate
that constructs the whole modulus is impractical: Q has approximately
6.37 × 10^62 decimal digits. This search is not evidence of primality
beyond excluding those factors.

### A073761: proper decimal periods

For each prime p ≤ 200000, a proper period divisible by 10 is possible
only if p is 1 mod 10. Factor p−1 and compute the exact order d by
repeatedly stripping a prime divisor q whenever 10^(d/q) ≡ 1 (mod p).
For the 1196 primes with 10 | d < p−1, start at remainder 1 and
iterate `digit, remainder = divmod(10*remainder, p)`. By long
division this is the same digit as `(10^k / p) % 10` at iteration k.
Each candidate had a digit exceed d/10 before or at the end of its
period. No counterexample was found up to the cutoff, and the
unbounded implication remains open.

In the preliminary map screens, all tested A383131 inputs of the three
residues with |n| ≤ 100000 reached 1 within 1000 iterations. All tested
A370394 starts in the three residues with n ≤ 100000 descended below
their starts within 1000 iterations. Neither screen justifies an
induction for unbounded inputs.
