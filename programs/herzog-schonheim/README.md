# Herzog–Schönheim conjecture (Erdős #274)

**Main result (Theorem N40319).** Every non-solvable group of order ≤ 40,319 satisfies the conjecture. The proof
does not use Menon's preprint. Paper (6 pages): [paper/hs40319.pdf](paper/hs40319.pdf); full write-up:
[shell/NONSOLVABLE40319.md](shell/NONSOLVABLE40319.md). The first order not covered is 40,320 (six pairs).

*Checking.* "Rechecked" below means: an agent that did not write the proof checked it, and separate code redid
every computation. It is not journal peer review. Theorems S, 6, 9′, 10 and 11 are Lean-checked (standard
axioms); the other lemmas, the per-group constants and the GAP conditions are paper proofs plus exact computation.

| Result | Scope | Status |
|---|---|---|
| [NONSOLVABLE40319.md](shell/NONSOLVABLE40319.md) | Every non-solvable group, order ≤ 40,319 (Theorem N40319) | Paper lemmas + exact computation, rechecked |
| [NONSOLVABLE20000.md](shell/NONSOLVABLE20000.md) | Every non-solvable group, order ≤ 20,000 (Theorem N20000) | Paper lemmas + exact computation, rechecked |
| [NONSOLVABLE.md](shell/NONSOLVABLE.md) | Every non-solvable group, order ≤ 6,719 (Theorem N) | Theorem S certificates, paper lemmas, rechecked |
| [This page, below](#statement) | Every group of order ≤ 5,000; solvable groups of six orders via Menon (unrefereed) | Computer-assisted, two implementations |
| [SHELL.md](shell/SHELL.md) | Cores A5, SL(2,5), A6, SL(2,9), 3.A6, Perf(1920,4) at {2,3,5}-smooth order | Theorem 6 in Lean; condition (\*) by GAP |
| [CORES.md](shell/CORES.md) | Every nonabelian simple core of order ≤ 20,160 and its perfect central covers, under a prime condition | Theorem S in Lean; row constants on paper |
| [MIXED.md](shell/MIXED.md) | Mixed-prime quotients (Theorems 9′, 10, 11) | Theorems in Lean; Lemma 12 constants and LP certificates on paper |
| [LARGEPRIMES.md](shell/LARGEPRIMES.md) | Cores A5, SL(2,5), A6 when 7 ∤ \|G\| (Theorem L) | Paper + exact computation, rechecked |
| [PRIME7.md](shell/PRIME7.md) | The prime 7 for nine quotients G/F₇ (Theorem P7) | Paper + exact computation, rechecked |
| [SLICE.md](shell/SLICE.md) | A5 with [G:F] ∈ {1260, 1680, 2772, 3024} | Paper, rechecked |

Earlier paper: [paper/hs20000.pdf](paper/hs20000.pdf). Papers are built with Tectonic from the `.tex` alongside.
Some pages use Menon's preprint, for its lemmas or for quotients of order ≥ 1440, and say where. Theorems N, N20000 and N40319 do not use it.

## Statement

**Herzog–Schönheim conjecture** (M. Herzog and J. Schönheim, Research problem no. 9, Canad. Math. Bull. 17 (1974), 150). If a group G is partitioned into finitely many, and at least two, cosets
g₁H₁, …, g_kH_k, then two of the subgroups have the same index: [G : H_i] = [G : H_j] for some i ≠ j.

For G = ℤ this is the Davenport–Mirsky–Newman–Rado theorem (1950s, answering Erdős): a partition of ℤ into at
least two arithmetic progressions repeats the largest difference. The group version is listed as Erdős Problem #274 (erdosproblems.com).

## Prior results

| Result | Reference |
|---|---|
| Uniform covers by subnormal subgroups (Sun 2004, J. Algebra 273, Thm 3.1 is the coset-union bound used below) | [arXiv:math/0306099](https://arxiv.org/abs/math/0306099) |
| All groups of order < 1440 (Margolis–Schnabel, Theorem A); G-harmonic tuples of length ≤ 4 are ℤ-harmonic (Theorem B) | [arXiv:1803.03569](https://arxiv.org/abs/1803.03569) |
| Simple groups and symmetric groups (Garonzi–Margolis) | [arXiv:2509.25118](https://arxiv.org/abs/2509.25118) |
| Solvable groups, finite or infinite (Menon; preprint, not refereed; the paper states the proof is formalized in Lean 4 with Mathlib) | [arXiv:2611.11002](https://arxiv.org/abs/2611.11002) |

## Order ≤ 5000 check: claim

> Every group of order ≤ 5000 satisfies the Herzog–Schönheim conjecture (Erdős #274), except possibly solvable
> groups of orders 1440, 2160, 2880, 3240, 4032 and 4320. Those follow from Menon's theorem for solvable groups
> (arXiv 2611.11002, with Lean; unrefereed, and its Lean was not rebuilt by us). Previous published bound:
> |G| < 1440 (Margolis–Schnabel, arXiv 1803.03569).

## Reduction to a least counterexample

1. **Finite groups suffice.** A coset partition of G descends to a partition of the finite quotient
   G/core(⋂H_i) with the same indices (Menon Lemma 2.2, from Korec–Znám Theorem 1).
2. **Least counterexample.** Call the solvable groups of the six orders above *excepted*. Suppose a non-excepted
   group of order ≤ 5000 fails, and let G be one of least order n, with a partition into k ≥ 2 cosets of
   pairwise distinct indices d_i. By Margolis–Schnabel Theorem A, n ≥ 1440.
3. **Index conditions.** Each d_i divides n, Σ 1/d_i = 1 and gcd(d_i, d_j) > 1 (MS Lemma 2.3 a–c). Every 3- and
   4-subset of the d_i is ℤ-harmonic (MS Theorem B). No 5-subset has the form (3, 3r₂, 6r₃, 6r₄, 6r₅) with
   r₂ odd and the r_i pairwise coprime (MS Proposition 4.7).
4. **No index 2.** If d_i = 2, the other cosets partition H_i with distinct indices d_j/2 (proof of MS Lemma
   2.3 d), so H_i (order n/2) fails. By minimality H_i is excepted, so n/2 ∈ {1440, 2160} and G, having a
   solvable subgroup of index 2, is a solvable group of order 2880 or 4320: excepted. Contradiction. So d_i ≥ 3.
5. **Candidate orders.** A group is non-solvable only if a nonabelian simple order divides its order. The
   nonabelian simple orders ≤ 5000 are 60, 168, 360, 504, 660, 1092, 2448, 2520, 3420, 4080 (GAP perfect-groups
   library). They divide 80 orders in 1440..5000 (`data/orders.txt`). The other 3481 orders have only solvable
   groups.

## Method

A *profile* is a set of distinct divisors d ≥ 3 of n meeting step 3. A counterexample of order n needs one.

- **R1, full divisor search.** Enumerate all profiles of n. Zero profiles clears every group of order n.
- **R2, residual search.** Only for non-solvable G. Let F = G^(∞), the last term of the derived series: F ≠ 1,
  F is perfect, and |F| divides n, so F is in the GAP perfect-groups library. For a subgroup H,
  [G:H] = [G:HF]·[F:F∩H], so every index is h·l with h | r = [G:F] and l a subgroup index of F. Rerun R1 on
  these values only, for every perfect F with |F| dividing n.
- **R3/R4, fibre count.** For the R2 survivors. A part is *universal* if F ≤ H_i (then d_i | r); universal
  parts cover r − t whole F-cosets. A non-universal part with d = h·l meets exactly r/h F-cosets, all among
  the other t, and fills |F|/l points of each. Necessary conditions: t = r·Σ_nonuniv 1/d_i is an integer ≥ 1;
  r/h ≤ t (R3); Σ r/h_i ≥ l_min·t (piece count); and, by Sun Thm 3.1 (G/F is solvable, so a composition series from F to G
  has prime-order factors),
  t ≥ #{x mod r : h_i | x for some non-universal i} (R4). The scripts enumerate every universal set and every
  choice of (h, l).

Control: with only the pairwise-gcd filter, both implementations reproduce the two order lists in the MS
proof of Theorem A (gcd even: 240, …, 1344; gcd divisible by 3: 360, 540, 720, 1080, 1260).

## Results for the 80 candidate orders

Counts from `verify.sh` (KEEP=1, `_run/table.md`). R1 columns are profile counts; R1 compares the full lists
of profiles, not only the counts. R2 lists the (F, count) pairs with survivors, where F is a perfect-groups
library id (order, number): (60,1) = A5, (120,1) = SL(2,5). All R2 lists agree tuple by tuple.

| order | rule | R1 author | R1 referee | R2 survivors (author = referee) | fibre test survivors |
|---|---|---|---|---|---|
| 1440 | R2 | 223 | 223 | 0 for every F | - |
| 1500 | R1 | 0 | 0 | - | - |
| 1512 | R1 | 0 | 0 | - | - |
| 1560 | R1 | 0 | 0 | - | - |
| 1620 | R1 | 0 | 0 | - | - |
| 1680 | R1 | 0 | 0 | - | - |
| 1740 | R1 | 0 | 0 | - | - |
| 1800 | R1 | 0 | 0 | - | - |
| 1848 | R1 | 0 | 0 | - | - |
| 1860 | R1 | 0 | 0 | - | - |
| 1920 | R1 | 0 | 0 | - | - |
| 1980 | R1 | 0 | 0 | - | - |
| 2016 | R1 | 0 | 0 | - | - |
| 2040 | R1 | 0 | 0 | - | - |
| 2100 | R1 | 0 | 0 | - | - |
| 2160 | R2 | 347 | 347 | 0 for every F | - |
| 2184 | R1 | 0 | 0 | - | - |
| 2220 | R1 | 0 | 0 | - | - |
| 2280 | R1 | 0 | 0 | - | - |
| 2340 | R1 | 0 | 0 | - | - |
| 2352 | R1 | 0 | 0 | - | - |
| 2400 | R1 | 0 | 0 | - | - |
| 2448 | R1 | 0 | 0 | - | - |
| 2460 | R1 | 0 | 0 | - | - |
| 2520 | R1 | 0 | 0 | - | - |
| 2580 | R1 | 0 | 0 | - | - |
| 2640 | R1 | 0 | 0 | - | - |
| 2688 | R1 | 0 | 0 | - | - |
| 2700 | R1 | 0 | 0 | - | - |
| 2760 | R1 | 0 | 0 | - | - |
| 2820 | R1 | 0 | 0 | - | - |
| 2856 | R1 | 0 | 0 | - | - |
| 2880 | R2+R3 | 24618 | 24618 (one-off run, not in verify.sh) | F=(60, 1): 68 | F=(60, 1): 0 |
| 2940 | R1 | 0 | 0 | - | - |
| 3000 | R1 | 0 | 0 | - | - |
| 3024 | R1 | 0 | 0 | - | - |
| 3060 | R1 | 0 | 0 | - | - |
| 3120 | R1 | 0 | 0 | - | - |
| 3180 | R1 | 0 | 0 | - | - |
| 3192 | R1 | 0 | 0 | - | - |
| 3240 | R2 | 124 | 124 | 0 for every F | - |
| 3276 | R1 | 0 | 0 | - | - |
| 3300 | R1 | 0 | 0 | - | - |
| 3360 | R1 | 0 | 0 | - | - |
| 3420 | R1 | 0 | 0 | - | - |
| 3480 | R1 | 0 | 0 | - | - |
| 3528 | R1 | 0 | 0 | - | - |
| 3540 | R1 | 0 | 0 | - | - |
| 3600 | R1 | 0 | 0 | - | - |
| 3660 | R1 | 0 | 0 | - | - |
| 3696 | R1 | 0 | 0 | - | - |
| 3720 | R1 | 0 | 0 | - | - |
| 3780 | R1 | 0 | 0 | - | - |
| 3840 | R1 | 0 | 0 | - | - |
| 3864 | R1 | 0 | 0 | - | - |
| 3900 | R1 | 0 | 0 | - | - |
| 3960 | R1 | 0 | 0 | - | - |
| 4020 | R1 | 0 | 0 | - | - |
| 4032 | R2 | 748 | 748 | 0 for every F | - |
| 4080 | R1 | 0 | 0 | - | - |
| 4140 | R1 | 0 | 0 | - | - |
| 4200 | R1 | 0 | 0 | - | - |
| 4260 | R1 | 0 | 0 | - | - |
| 4320 | R2+R4 | not run (timed out) | not run | F=(60, 1): 1, F=(120, 1): 1 | F=(60, 1): 0; F=(120, 1): 0 |
| 4368 | R1 | 0 | 0 | - | - |
| 4380 | R1 | 0 | 0 | - | - |
| 4440 | R1 | 0 | 0 | - | - |
| 4500 | R1 | 0 | 0 | - | - |
| 4536 | R1 | 0 | 0 | - | - |
| 4560 | R1 | 0 | 0 | - | - |
| 4620 | R1 | 0 | 0 | - | - |
| 4680 | R1 | 0 | 0 | - | - |
| 4704 | R1 | 0 | 0 | - | - |
| 4740 | R1 | 0 | 0 | - | - |
| 4800 | R1 | 0 | 0 | - | - |
| 4860 | R1 | 0 | 0 | - | - |
| 4872 | R1 | 0 | 0 | - | - |
| 4896 | R1 | 0 | 0 | - | - |
| 4920 | R1 | 0 | 0 | - | - |
| 4980 | R1 | 0 | 0 | - | - |

The other 3481 orders in 1440..5000: R1 gives 0 profiles at every order, in both implementations.

Hand certificates (`src/referee/cert4320.py`, checked by `src/check.py`):

- **2880, F = A5, r = 48.** All 68 profiles contain 4, 6, 8, 12, 16, 18. No A5 index divides 4, 8 or 16, so
  they are universal: 12 + 6 + 3 = 21 cosets. If 6 is non-universal then h = 1 and it meets all 48 cosets, so
  6 is universal: 29. If 12 is non-universal then h ≤ 2 and it meets ≥ 24 > 19 cosets, so it is universal:
  33, leaving t ≤ 15. 18 can only be non-universal with h = 3, meeting 16 > 15 cosets. (R3; no Sun.)
- **4320, F = A5, r = 72** (one profile). In turn 3, 9, 6, 12, 18 must be universal (each alternative meets
  more cosets than remain), so t ≤ 18. 45 forces h = 9 (h = 3 meets 24); 48 has h ∈ {8, 4}, and h = 4 gives
  |4ℤ ∪ 9ℤ| = 24 > 18 in ℤ/72, so h = 8 and t ≥ |8ℤ ∪ 9ℤ| = 16. So 24 is not universal (that leaves t ≤ 15);
  it has h = 4 (h = 2 meets 36), and |4ℤ ∪ 9ℤ| = 24 > 18. (R4.)
- **4320, F = SL(2,5), r = 36** (same profile). As above, 3, 9, 6, 12, 18 are universal and t ≤ 9; 24
  forces h = 4 and 45 forces h = 9; |4ℤ ∪ 9ℤ| = 12 > 9 in ℤ/36. (R4.)

## Trust base

- **GAP** (4.x), the perfect-groups library (complete for orders ≤ 5000; `simple.g` checks availability):
  the simple orders, hence the 80 candidate orders, and the subgroup index sets Idx(F) of every perfect F.
- **Python 3**, standard library only, exact integer and `Fraction` arithmetic.
- **Cited theorems:** Margolis–Schnabel Theorem A, Lemma 2.3, Theorem B and Proposition 4.7; Sun 2004
  Theorem 3.1; Menon Lemma 2.2 (with Korec–Znám); Menon's main theorem for the excepted solvable groups only.
  `vprof.py` checks ℤ-harmonicity both by brute force and by the classification in the MS proof of Theorem B,
  and aborts on any disagreement.
- **SmallGroups**, only for an optional cross-check at 1440 (`src/referee/g1440b.g`, about 6 s; not run by
  `verify.sh`): the 93 non-solvable groups of order 1440 have no subgroup of order 45, while all 223 R1
  profiles contain index 32. Not load-bearing.
- **Not used:** Lean.

## Limits

- R1 was not completed at 4320 (the author's run timed out at 900 s). At 2880 both implementations give 24618
  profiles, but `verify.sh` runs only the author's (53 s); the referee's took 781 s in a one-off run and was
  compared by count only. Both orders rest on R2 plus the fibre count.
- The fibre count without Sun's bound (R3) exists only in the referee's code (`vresidue.py ... noSun`) and is
  run only at 2880. At 4320 that control did not finish.
- MS Proposition 4.7 is load-bearing. Without it (referee's measurement, not rerun here), R1 leaves 2520, 3024, 3780 and 4536, and R2 leaves 2160
  (123 profiles) and 3240 (2436).
- The search code has not been formally verified. The two implementations were written separately; they
  share the GAP tables, which `verify.sh` regenerates with each side's own GAP script and compares.

## Reproduce

Requirements: GAP 4 with its default packages (perfect-groups library), `python3` (3.9 or later), a POSIX shell.

```sh
./verify.sh                    # uses `gap` on PATH
GAP=/path/to/gap ./verify.sh   # or name the GAP binary
JOBS=4 KEEP=1 ./verify.sh      # parallel jobs (default 4); KEEP=1 keeps outputs in _run/
```

`verify.sh` regenerates the GAP tables, runs both implementations of R1 (78 candidate orders, the author's at 2880, and the 3481
other orders), R2 (six orders), the fibre count (2880, 4320) and the certificates, then `src/check.py` compares
everything and prints `ALL OK`. Reference run (Apple silicon laptop, 4 jobs, GAP 4.16.1,
Python 3.15): 3 min 11 s wall clock, `ALL OK`.

Layout: `src/author/` (profiles.py = R1, refine.py = R2, residue.py = fibre count, perfect_idx.g),
`src/referee/` (vprof.py, vrefine.py, vresidue.py, cert4320.py, perf.g, simple.g), `src/check.py`,
`data/orders.txt`, `data/rules_by_order.yaml` (the referee's per-order record).

Changes from the original runs: the scripts load the GAP index table with `import` instead of `exec(open(...))`
(re-running `refine.py` on the six orders gives byte-identical output); `perf.g` no longer writes an unused
second table (its index table is unchanged); `verify.sh` replaces the original shell drivers, which used
absolute paths.
