# Herzog–Schönheim for every non-solvable group of order at most 20000

*Status:* paper lemmas plus exact computation. A non-author referee inside the project recomputed every lattice, every pair and every constant with its own code ([nonsolvable20000/referee/verdict.yaml](nonsolvable20000/referee/verdict.yaml): PASS on every item). Not Lean: Theorem B and the per-group computations are on paper and in exact code. (The inherited Theorems 6, 10 and S are Lean-checked.) Author: Nguyen Vu Le, with Claude agents.

*Credit.* The index test F1S below is standard. It rests on fact F1 ([KZ]; [Sun] Lemma 2.1; [Menon] Lemma 2.1). No novelty is claimed for the test. Lemmas DP, I2 and 13440 are short facts of elementary group theory.

## Statement

**Theorem N20000.** Let G be a non-solvable finite group with |G| ≤ 20000, and F = G^(∞). Then G is HS. More precisely:

- if (|G|, F) is not one of the 21 Theorem B pairs (§2), every part of every coset partition of G with pairwise distinct indices contains F;
- if (|G|, F) is a Theorem B pair, G has no coset partition with at least 2 parts and pairwise distinct indices.

*Why HS.* Suppose every part contains F. Then the partition descends to G/F with the same distinct indices. G/F is solvable of order r = |G|/|F|. In the range 6720..20000 the largest r is 333 (F = A5, |G| = 19980). So r < 1440, and Margolis–Schnabel [MS] gives one part. For |G| ≤ 6719 this is [NONSOLVABLE.md](NONSOLVABLE.md) Theorem N. **Menon's main theorem is not used.**

**Extension.** [NONSOLVABLE40319.md](NONSOLVABLE40319.md) (Theorem N40319) raises the bound to 40319. Order 40320 has six open pairs.

Compared with Theorem N (n ≤ 6719): the bound rises to 20000, with no exception list. The 21 pairs that Theorem S cannot close (NONSOLVABLE.md, Lemma LB) are settled by Theorem B.

## 1. The index test

Λ(X) is the set of proper subgroup indices of a finite group X. All its elements are > 1. For a finite set L of integers, s(L) is the largest Σ_{d∈S} 1/d over subsets S ⊆ L of pairwise non-coprime integers.

**F1** ([KZ]; [Sun] Lemma 2.1; [Menon] Lemma 2.1). Two left cosets xA, yB of a finite group with coprime indices meet. *Proof.* Let the indices be a and b. [G : A ∩ B] is divisible by a and by b, so by ab. Hence |A ∩ B| ≤ |G|/(ab), and |AB| = |A||B|/|A ∩ B| ≥ |G|. So x⁻¹y ∈ AB. □

**Lemma F1S (standard).** If s(Λ(G)) < 1, then G is HS.

*Proof.* Let G = ⊔_{i=1}^k g_iH_i with k ≥ 2 and distinct indices d_i. No d_i is 1, since k ≥ 2. Counting gives Σ 1/d_i = 1. The parts are disjoint, so by F1 any two indices are non-coprime. So {d_i} is a pairwise non-coprime subset of Λ(G) with reciprocal sum 1. Hence s(Λ(G)) ≥ 1. □

**Computing s.** Two integers with prime supports A, B are non-coprime iff A ∩ B ≠ ∅. Integers with the same support are pairwise non-coprime. So a maximal clique is a union of whole support classes. Hence s(L) is the largest weight of L on a pairwise intersecting family of supports. Two codes compute it, both in exact rationals:

- support families (author `s_A`; referee `s_value`);
- Bron–Kerbosch over the non-coprimality graph (author `s_B`; referee `s_value_elem`).

They agree on every input.

## 2. Theorem B (the 21 pairs)

### Which groups occur

**Lemma DP.** Let F = G^(∞) and [G : F] = p, with p prime, p ∤ |F| and p ∤ |Aut(F)|. Then G = F × C_p, and Λ(G) = Λ(F) ∪ p·(Λ(F) ∪ {1}).

*Proof.* A Sylow p-subgroup P has order p, and P ∩ F = 1. P acts on F by an automorphism of order dividing p. This automorphism is trivial, so G = F × P. The orders of F and P are coprime. So every subgroup K is (K ∩ F) × (K ∩ P), with index [F : K ∩ F]·[P : K ∩ P]. □

Inputs. |Aut(F)| is 23040, 1920, 7680, 7680, 23040, 1920, 1920, 1920 and 1440 for PerfectGroup(960,1), (960,2), (1920,1), (1920,2), (1920,3), (1920,5), (1920,6), (1920,7) and (2160,1). All are {2,3,5}-numbers. The formula equals GAP's full lattice of F × C_p in all 17 cases (author and referee).

For r = 1 (10080#1 = A5 × L3(2), and 14520#1 = 11²:SL(2,5)), G = F.

**Lemma 13440.** Let |G| = 13440 and F = G^(∞) ∈ {960#1, 960#2}. Let P be a Sylow 7-subgroup. Then G₀ := FP ≅ F × C7 is the unique subgroup of index 2. Also Λ(G) ⊆ {2} ∪ Λ(G₀) ∪ 2Λ(G₀).

*Proof.* G/F has order 14, so its Sylow 7-subgroup is normal. Hence FP ⊴ G. Also FP = F × P, because 7 ∤ |Aut(F)|. An index-2 subgroup S is normal with abelian quotient, so S ⊇ G′ ⊇ F. S/F is the unique subgroup of order 7 of G/F, so S = FP. For K ≤ G, [G : K] = [G : KG₀]·[G₀ : K ∩ G₀], and the first factor is 1 or 2. □

**Lemma I2.** Let S ⊴ G have index 2. Suppose a coset partition of G with distinct indices and k ≥ 2 parts contains a coset xS. Then the other parts, translated into S, form a coset partition of S with distinct indices and at least 2 parts.

*Proof.* Every other part gK lies in the other coset yS. So g ∈ yS and K ≤ S. Then y⁻¹gK is a left coset of K in S, of index [G : K]/2. So the indices stay distinct. A single other part would be yS, of index 2. That repeats the index of xS. □

### The values of s

Exact values. Author and referee agree in every row.

| pair (n, F) | G | s | 1 − s |
|---|---|---|---|
| 6720, 960#1 and 960#2 | F × C7 | 571/840 | 269/840 ≈ 0.320 |
| 10560, 960#i | F × C11 | 571/880 | 309/880 ≈ 0.351 |
| 12480, 960#i | F × C13 | 3997/6240 | 2243/6240 ≈ 0.359 |
| 16320, 960#i | F × C17 | 1713/2720 | 1007/2720 ≈ 0.370 |
| 18240, 960#i | F × C19 | 571/912 | 341/912 ≈ 0.374 |
| 13440, 1920#1 | F × C7 | 1283/1680 | 397/1680 ≈ 0.236 |
| 13440, 1920#2, #3, #5 | F × C7 | 1231/1680 | 449/1680 ≈ 0.267 |
| 13440, 1920#6 | F × C7 | 1151/1680 | 529/1680 ≈ 0.315 |
| 13440, 1920#7 | F × C7 | 401/560 | 159/560 ≈ 0.284 |
| 15120, 2160#1 | F × C7 | 34/45 | 11/45 ≈ 0.244 |
| 14520, 14520#1 | F | 443/726 | 283/726 ≈ 0.390 |
| 10080, 10080#1 | F = A5 × L3(2) | 2389/2520 | 131/2520 ≈ 0.052 |
| 13440, 960#i (every G) | set Λ(G₀) ∪ 2Λ(G₀) | 1403/1680 | 277/1680 ≈ 0.165 |

For the last row, adding the index 2 to the set gives s = 2243/1680 > 1. So Lemma I2 is needed.

**Theorem B.** Let (n, F) be one of the 21 pairs in the table: 2 at each of 6720, 10560, 12480, 16320, 18240 and at 13440 with core 960#i; 6 at 13440 with core 1920#i; and (15120, 2160#1), (10080, 10080#1), (14520, 14520#1). Then every G of order n with G^(∞) = F has no coset partition with at least 2 parts and distinct indices.

*Proof.*
- r prime or r = 1: G is as in Lemma DP, or G = F. The table gives s(Λ(G)) < 1. Apply Lemma F1S.
- (13440, 960#i): take such a partition. Suppose a part has index 2. By Lemma 13440 it is a coset of G₀. Lemma I2 gives a partition of G₀ = F × C7 with at least 2 parts and distinct indices. This contradicts the (6720, F) row. Otherwise every index lies in Λ(G₀) ∪ 2Λ(G₀). This set has s = 1403/1680 < 1, and the proof of Lemma F1S gives a contradiction. □

### Hand check of the 6720 row

By Lemma DP, Λ(G) = Λ(F) ∪ 7(Λ(F) ∪ {1}), with

Λ(F) = {5, 6, 10, 12, 15, 16, 20, 30, 40, 60, 80, 96, 120, 160, 192, 240, 320, 480, 960}.

The supports in Λ(F) are {5}, {2}, {2,3}, {2,5}, {3,5} and {2,3,5}. Multiplying by 7 adds 7 to each support, and 7 itself adds {7}.

- Supports containing 2: (8/7)·567/960 = 567/840.
- Drop {2} and {2,7} (16 and 112); add {3,5} and {3,5,7} (15 and 105): (8/7)·571/960 = 571/840.
- Supports containing 5: (8/7)·508/960 = 508/840.
- Supports containing 7: (1/7)(1 + 823/960) = 1783/6720.

A 7-free support can also meet a 7-support. This gives three more maximal families. Class weights in units of 1/960 are {5} 192, {2} 60, {2,3} 255, {2,5} 189, {3,5} 64, {2,3,5} 63.

- {2,7}, {3,5,7}, {2,3}, {2,5}, {2,3,5}, {2,3,7}, {2,5,7}, {2,3,5,7}: 209/336.
- {5,7}, {2,3,7}, {2,5}, {3,5}, {2,3,5}, {2,5,7}, {3,5,7}, {2,3,5,7}: 85/192.
- {2,7}, {5,7}, {2,5}, {2,3,5}, {2,3,7}, {2,5,7}, {3,5,7}, {2,3,5,7}: 2587/6720.

These are the 7 maximal cliques that the Bron–Kerbosch code reports. The largest weight is 571/840, so s = 571/840 < 1. Both codes give this value.

### Second sources

- Λ(F × C_p): Lemma DP by hand, and GAP's full lattice of F × C_p (17/17 equal, author and referee).
- Λ(10080#1), the thinnest margin (131/2520): four sources give the same 56 indices. They are the author's lattice, the author's Goursat count from the lattices of A5 and L3(2), the referee's lattice, and the referee's cyclic-extension lattice of an explicit A5 × L3(2) (isomorphism checked). The best clique is all even indices.
- Λ(14520#1): the referee's full lattice (27 indices) gives s = 443/726. The author also gives a bound with no lattice of the order-14520 group. Put N = 11² and Q = SL(2,5). An index lies in Λ(Q), or it is h·l with h ∈ Λ(Q) ∪ {1} and l ∈ {11, 121}. This gives s ≤ 71/120 + 43/242 = 11171/14520 ≈ 0.769.
- (13440, 960#i): the superset in Lemma 13440 is the proof. As a consistency check, the author built 10 such groups G (C7 × Q or C7 ⋊ Q, with Q = F × C2 or the preimage of an order-2 subgroup of Out(F)). For each, Λ(G) ∖ {2} lies in the superset.

## 3. The census from 6720 to 20000

For each n in 6720..20000 and each perfect F with |F| dividing n, one proved result closes the pair (n, F). The GAP perfect-groups library is complete to order 20160. There are 101 perfect groups F of order ≤ 20000, and the referee computed the full subgroup lattice of each.

| Rule | Source | Pairs |
|---|---|---|
| S1: GP(min Λ(F))·Π_{primes(n)} ≤ 1 | [CORES.md](CORES.md) Corollary S1 | 289 |
| T6: (\*) and {2,3,5}-smooth n | [SHELL.md](SHELL.md) Theorem 6 (Lean) | 55 |
| T11S: c_S(F)·σ(m)/m < 1 | [MIXED.md](MIXED.md) Theorem 11 with Lemma 12 | 324 |
| T10: Crit(F, r) by exact search | [MIXED.md](MIXED.md) Theorem 10 (Lean) | 10 |
| class split | Theorem S (Lean) with an LSB from [NONSOLVABLE.md](NONSOLVABLE.md) Lemma X or Lemma J | 158 |
| Theorem B | §2 here | 20 |
| total | | 856 |

The 856 pairs cover 299 orders n. Counts are the referee's (`referee/part2.out`).

Notes:
- S1 reaches equality 1 in some pairs. Those use the strictness step.
- T6 uses F = 60#1, 120#1, 1920#4, 3840#6, 4860#2 and 9720#2.
- T11S: the referee also ran the brute-force Crit of Theorem 10 on all 324 pairs. All give R < 1, with largest R = 839/945.
- T10: the 10 pairs are (7560, A5), (10080, A5), (10080, SL(2,5)), (12600, A5), (12600, SL(2,5)), (15120, A5), (15120, SL(2,5)), (15120, A6), (17640, A5) and (19800, A5). The largest R is 1783/1890. A control run reproduces four R values of MIXED.md.
- Class splits: the referee rebuilt each certificate from its own Λ(F). It checked that the classes partition Λ(F), that each Σ_k is minimal, and recomputed every constant and γ. In all 158, Π_P(c₀ + γ) ≤ 1; 127 sit at exactly 1 and use the strictness step.
- Theorem B: 21 pairs, but (15120, 2160#1) also closes by T11S (c_∅·σ(7)/7 < 1; brute-force R = 34/45). The table counts it there.

The author's census (`nonsolvable/data/census.yaml`) agrees pair by pair: its 567 non-S1 entries equal the referee's non-S1 set (0 missing, 0 extra). Only labels differ. Census T10 becomes T11S (2) or T10 (1). Census T11LP (9) is closed here by T10. The census entry "open" for (15120, 2160#1) is T11S.

## Caveats (from the referee)

- One software source: the GAP perfect-groups library and `ConjugacyClassesSubgroups`. Lemmas GP, X, J and 12 are paper proofs.
- 27 certificate groups F are first used above 6719 (for example 15360#1–7, 7680#1–5 and 17280#1). The Theorem N referee did not check them. This referee recomputed their constants.
- Two lattices needed a rerun; both completed. 2688#3 ran separately in `latE.g`. 15120#1 hit a GAP error and ran in `latD.g`. 15120#1 closes only by S1. 2688#3 feeds one class-split pair, and its Λ equals `certs.yaml`.

## Limits

- **The bound stops at 20000** because the census stops there. The census above 20000 is in [NONSOLVABLE40319.md](NONSOLVABLE40319.md).
- **Solvable groups are not covered.** All groups of order ≤ 5000 are HS by profile search ([README.md](../README.md)). Solvable groups above that follow from Menon's theorem, which is unrefereed.
- **Not Lean.** Theorem B, Lemmas DP, I2 and 13440, and the per-group computations are on paper or in exact Python and GAP.

## Checks

| Check | Author (`nonsolvable20000/author/`) | Referee (`nonsolvable20000/referee/`, own code) |
|---|---|---|
| Lemmas F1S, DP, I2, 13440 | this file | re-derived (`verdict.yaml`, part 1) |
| \|Aut(F)\|, \|Z(F)\|, Λ(F) for the Theorem B cores | `data.g`, `data.log` | `part1.g`, `part1.log`; `lat*.log` |
| Λ(F × C_p) = formula, 17/17 | `lat2.g`, `lat2.log`, `s.log` §1 | `part1.log`, `part1.py`, `part1.out` |
| s values, two codes each | `s.py`, `s.log` §2–3 | `common.py`, `part1.py`, `part1.out` |
| Λ(10080#1), second source | `gour.g`, `gour.log` (Goursat) | `g10080.g`, `g10080.log` (cyclic-extension lattice) |
| Λ(14520#1) | `s.log` §5 (bound 11171/14520) | `latC.log` (full lattice, s = 443/726) |
| 13440, every G | `lat2.log` (10 groups), `s.log` §3 | `part1.out` (superset) |
| Library complete; 101 perfect F | `nonsolvable/data/census.yaml` | `perf0.g`, `perf0.log` |
| Full lattices of the 101 F | `nonsolvable/data/certs.yaml` (55 F) | `lat_body.g`, `lat_body2.g`, `latA.g`, `latA2.g`, `latB.g`, `latC.g`, `latD.g`, `latE.g` and their `.log` files |
| Classification of 856 pairs | census | `common.py`, `part2.py`, `part2.out` |
| T11S by brute-force Crit | | `t11x.py`, `t11x_0.out`, `t11x_1.out` |
| T10 by brute-force Crit; controls | census | `t10.py`, `t10_7560_10080_15120.out`, `t10_12600_17640_19800.out`, `t10_ctrl.out` |

Distinct-index partitions do not exist at the testable orders. So no random partition test applies here.

## Trust base

- Margolis–Schnabel Theorem A (all groups of order < 1440).
- F1 ([KZ]).
- [Sun] Theorem 3.1, through the census rules S1, T6, T10, T11 and Theorem S.
- The census rules with their own sources. Theorem 6, Theorem 10 and Theorem S are Lean-checked. S1 is Theorem S with one class; its constant comes from Lemma GP (paper). Lemma 12, Lemma X and Lemma J are paper proofs.
- [Menon] Lemma 2.5 (weight of an up-set), only inside the inherited rules (for example MIXED.md Lemma 12; Lean form `DivisorWeight.W_up_heads`). Menon's main theorem is not used.
- GAP 4 with the perfect-groups library, subgroup lattices and `AutomorphismGroup`.
- Python 3, standard library, exact `Fraction` arithmetic.

## Reproduce

From `nonsolvable20000/referee/` (GAP 4 and Python 3). Run each command from that folder; all paths are relative.

```sh
gap -q -b perf0.g                    # library check, maximal subgroups -> perf0.log
for f in latA latA2 latE latB latC latD; do gap -q -b $f.g; done   # lattices -> lat*.log
gap -q -b part1.g                    # |Aut(F)|, lattices of F x C_p -> part1.log
gap -q -b g10080.g                   # second source for 10080#1 -> g10080.log
python3 -B part1.py                  # Theorem B rows -> part1.out
python3 -B part2.py                  # all 856 pairs -> part2.out (and part2.pkl)
python3 -B t10.py ctrl               # controls -> t10_ctrl.out
python3 -B t10.py 7560 10080 15120   # -> t10_7560_10080_15120.out
python3 -B t10.py 12600 17640 19800  # -> t10_12600_17640_19800.out
python3 -B t11x.py 0 2; python3 -B t11x.py 1 2   # -> t11x_0.out, t11x_1.out
```

The loop does not run unattended. `latA.g` does not finish 2688#3 in the default representation; interrupt it after 2688#2, and `latE.g` computes 2688#3. `latC.g` enters GAP's break loop at 15120#1; quit it, and `latD.g` continues from there. So `latA.log` and `latC.log` are partial by design and have no DONE line. `part1.py` and `part2.py` read `nonsolvable/data/certs.yaml` and `census.yaml` as data only.

From `nonsolvable20000/author/`:

```sh
gap -q -b data.g    # -> data.log
gap -q -b lat2.g    # -> lat2.log
gap -q -b gour.g    # -> gour.log
python3 -B s.py     # -> s.log
```


## References

Full list: [SHELL.md](SHELL.md#references).

- [HS] M. Herzog and J. Schönheim, Research problem no. 9, Canad. Math. Bull. 17 (1974), 150.
- [KZ] I. Korec and Š. Znám, On disjoint covering of groups by their cosets, Math. Slovaca 27 (1977), 3–7 (fact F1).
- [Sun] Z.-W. Sun, On the Herzog–Schönheim conjecture for uniform covers of groups, J. Algebra 273 (2004), 153–175. [arXiv:math/0306099](https://arxiv.org/abs/math/0306099)
- [MS] L. Margolis and O. Schnabel, The Herzog–Schönheim conjecture for small groups and harmonic subgroups, Beitr. Algebra Geom. 60 (2019), 399–418. [arXiv:1803.03569](https://arxiv.org/abs/1803.03569)
- [Menon] M. Menon, The Herzog–Schönheim conjecture for solvable groups, preprint (unrefereed), arXiv:2611.11002v1, 7 Nov 2026. [arXiv:2611.11002](https://arxiv.org/abs/2611.11002). Lean source: github.com/Jostamon/erdos274-hs-solvable.
