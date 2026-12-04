# Herzog–Schönheim for every non-solvable group of order at most 40319

*Status:* paper lemmas plus exact computation. A non-author referee inside the project re-ran the census of all 1371 pairs and recomputed the six whole-group lattices behind rule B\*, with its own code ([nonsolvable40319/referee/verdict.yaml](nonsolvable40319/referee/verdict.yaml): PASS on every item, 0 FAIL). Not Lean: Lemma C, rule B\*, Lemma Iq and the per-group computations are on paper and in exact code. (The inherited Theorems 6, 10 and S are Lean-checked.) Author: Nguyen Vu Le, with Claude agents.

*Credit.* Lemma C is the coset argument behind fact F1 ([KZ]; [Sun] Lemma 2.1; [Menon] Lemma 2.1). Rule B\* is the index test F1S of [NONSOLVABLE20000.md](NONSOLVABLE20000.md) with Lemma C added. Lemma Iq is Lemma I2 of that file for a prime q. No novelty is claimed for these tests. (Lemma C here is not Lemma C of CORES.md.)

## Statement

**Theorem N40319.** Let G be a non-solvable finite group with |G| ≤ 40319, and F = G^(∞). Then G is HS. More precisely, for 20001 ≤ |G| ≤ 40319:

- if the pair (|G|, F) closes by S1, T6, T11S, SPLIT or T10 (1312 pairs, §2), every part of every coset partition of G with pairwise distinct indices contains F;
- if (|G|, F) closes by rule B or rule B\* (59 pairs), G has no coset partition with at least 2 parts and pairwise distinct indices.

For |G| ≤ 20000 this is [NONSOLVABLE20000.md](NONSOLVABLE20000.md) Theorem N20000.

*Why HS.* Suppose every part contains F. Then the partition descends to G/F with the same distinct indices. G/F is solvable of order r = |G|/|F|. Here |F| ≥ 60, so r ≤ ⌊40319/60⌋ = 671. The census attains r = 671 at (40260, A5). So r < 1440, and Margolis–Schnabel [MS] gives one part. **Menon's main theorem is not used.**

Compared with Theorem N20000: the bound rises from 20000 to 40319. Three pairs fail every census rule. They are settled by rule B\* (§3, §4). The next order, 40320, is not covered (§5).

## 1. Method

Λ(X) is the set of proper subgroup indices of X. s(L) is the largest Σ_{d∈S} 1/d over pairwise non-coprime subsets S ⊆ L (as in NONSOLVABLE20000.md §1).

For each n in 20001..40319 and each perfect F with |F| dividing n, the rules below are tried in this order. A pair counts under the first rule that closes it.

**Lemma DIV.** Let |G| = n, F = G^(∞) and r = n/|F|. Put L(F, r) = Div(r)·(Λ(F) ∪ {1}) ∖ {1}. Then Λ(G) ⊆ L(F, r).

*Proof.* Let K < G. F is normal, so KF is a subgroup. Then [G : K] = [G : KF]·[KF : K]. The first factor divides [G : F] = r. The second is [F : K ∩ F], which lies in Λ(F) ∪ {1}. The product is > 1. □

Rule B is s(L(F, r)) < 1. By Lemma DIV and Lemma F1S (NONSOLVABLE20000.md), every G of the pair is then HS with no partition at all. Rule B needs no Lemma DP and no |Aut(F)|.

**Supersets.** Every proper subgroup lies in a maximal subgroup. So Λ(F) ⊆ Λ⁺(F) := {d : d divides |F|, d > 1, and d is a multiple of a maximal index}. The two sets have the same divisibility-minimal elements, so S1 is unchanged. The other rules only get harder when Λ grows. So a rule that closes a pair on Λ⁺(F) also closes it on Λ(F).

- The author used full lattices for 35 of the 90 cores of order 20001..40000, and Λ⁺(F) for 55 (21504#5–22 and 30720#1–37).
- The referee used Λ⁺(F) for 86 of the 90. It computed full lattices only for 20160#1–3 and 21600#1. Its rule counts equal the author's.

## 2. The census from 20001 to 40319

The GAP perfect-groups library is complete at every order ≤ 40320 (`NumberPerfectGroups` ≠ fail). There are 90 perfect groups F with 20001 ≤ |F| ≤ 40319, and none with 40001 ≤ |F| ≤ 40319.

| Rule | Source | Pairs |
|---|---|---|
| S1: GP(min Λ(F))·Π_{primes(n)} ≤ 1 | [CORES.md](CORES.md) Corollary S1 | 452 |
| T6: (\*) and {2,3,5}-smooth n | [SHELL.md](SHELL.md) Theorem 6 (Lean) | 48 |
| T11S: c_S(F)·σ(m)/m < 1 | [MIXED.md](MIXED.md) Theorem 11 with Lemma 12 | 545 |
| SPLIT | Theorem S (Lean) with an LSB from [NONSOLVABLE.md](NONSOLVABLE.md) Lemma X or Lemma J | 228 |
| B: s(L(F, r)) < 1 | Lemma DIV with Lemma F1S | 56 |
| T10: Crit(F, r) by exact search | [MIXED.md](MIXED.md) Theorem 10 (Lean) | 39 |
| B\*: s\*(G; E) < 1 | §3 and §4 here | 3 |
| total | | 1371 |

The 1371 pairs cover 454 orders n. Counts are the referee's (`referee/census_main.out`). The author's census gives the same count for every rule (`author/census_20001_40000.out`: 1362 pairs; `author/census_40001_40319.out`: 9 pairs).

Notes:
- **S1 and SPLIT.** Some pairs reach equality 1 and use the strictness step. SPLIT: 181 pairs use certificates from `nonsolvable/data/certs.yaml`, and 47 use class splits found by the referee's own search. The author's `verify.py` rechecked every S1, T6 and SPLIT label with a second GP and Lemma X code (0 failures).
- **T6.** The label of 21600#1 depends on its lattice. On Λ⁺ it closes by SPLIT. The referee's full lattice (`lat_new2.log`) satisfies (\*) and gives T6, as in the author's census.
- **T11S.** The constants are those of MIXED.md Lemma 12. The author also ran the brute-force Crit of Theorem 10 on 542 of the 545 pairs (3 skipped: more than 175 up-sets). All give R < 1, with largest R = 32/35.
- **B.** The largest value is s = 637/660, at (31680, 960#i, r = 33).
- **T10.** The 39 pairs are: A5 (60#1) at n = 20160, 22680, 23400, 25200, 27720, 30240, 30600, 32760, 34200, 35280, 37800, 39600; SL(2,5) (120#1) at 20160, 25200, 30240, 35280, 37800, 39600; A6 (360#1) and SL(2,9) (720#1) at 30240; 960#1, #2 at 20160, 21120, 24960, 26880, 32640, 36480 (r = 21, 22, 26, 28, 34, 38); 1920#1, #2, #3, #5, #6, #7 at 26880 (r = 14); and (29040, 14520#1). The largest R is 3671/3780, at (30240, 120#1, r = 252) and (30240, 60#1, r = 504). Control runs reproduce R values of MIXED.md and 1783/1890 of Theorem N20000.
- **Control.** The same census code on 6720..20000 gives S1 289, T6 55, T11S 324, SPLIT 158, B 18 and 12 pairs left (T10 10, Lemma 13440 2). These are the counts of Theorem N20000 (author and referee).

## 3. Rule B\*

**Lemma C.** Let H, K ≤ G.

1. If two left cosets xH and yK are disjoint, then HK ≠ G.
2. Whether HK = G depends only on the conjugacy classes of H and K.
3. HK = G if and only if |H|·|K| = |G|·|H ∩ K|.

*Proof.*
1. Suppose HK = G. Then x⁻¹y = hk with h ∈ H, k ∈ K. So xh = yk⁻¹ lies in both cosets.
2. Suppose HK = G, and let a, b ∈ G. Write ab⁻¹ = hk. Then H(ab⁻¹)K = HhkK = HK = G. So H^a K^b = a⁻¹Ha·b⁻¹Kb = a⁻¹(H ab⁻¹ K)b = a⁻¹Gb = G. The converse is the same with a⁻¹, b⁻¹.
3. |HK| = |H||K|/|H ∩ K|. □

Call two classes *compatible* if HK ≠ G for representatives H, K. By part 2 this does not depend on the representatives. By part 3 it is an exact test.

**Rule B\*.** Let E be a set of conjugacy classes of subgroups of G that contains the class {G}. Let s\*(G; E) be the largest Σ 1/[G : H] over sets of subgroup classes that avoid E, have pairwise distinct indices, and are pairwise compatible. Suppose no part of a coset partition of G with at least 2 parts and distinct indices lies in a class of E. If s\*(G; E) < 1, then G has no such partition.

*Proof.* Let G = ⊔_{i=1}^k g_iH_i with k ≥ 2 and distinct indices. Counting gives Σ 1/[G : H_i] = 1. Distinct indices give distinct classes. No class lies in E. The parts are pairwise disjoint, so by Lemma C the classes are pairwise compatible. So the classes of the H_i form an admissible set of weight 1, and s\*(G; E) ≥ 1. □

Coprime indices give HK = G (fact F1). So s\*(G; E) is at most the s-value of the indices outside E, and rule B\* refines Lemma F1S.

**Lemma Iq.** Let S ⊴ G have prime index q. Suppose a coset partition of G with distinct indices and k ≥ 2 parts has a part xS. Then S has a coset partition with distinct indices and at least 2 parts.

*Proof.*
1. Take another part gK. Suppose K ⊄ S. Then S < KS ≤ G, and q is prime, so KS = G. The cosets gK and xS meet if and only if g⁻¹x ∈ KS. So gK meets xS, a contradiction. Hence K ≤ S, and gK lies in the single coset gS.
2. Take a coset yS ≠ xS. It exists because q ≥ 2. It is the disjoint union of the parts it contains. Translate by y⁻¹. Each part becomes a left coset of a subgroup K ≤ S, with index [S : K] = [G : K]/q. These indices are still pairwise distinct.
3. If yS held a single part, that part would be yS itself, of index q. This repeats the index of xS. So yS holds at least 2 parts. □

For q = 2 this is Lemma I2 of NONSOLVABLE20000.md.

**Lemma U.** Let F ⊴ G be perfect with [G : F] = q ≤ 4. Then F is the only subgroup of G of index q.

*Proof.* A perfect group has no proper subgroup of index m ≤ 4. Such a subgroup would give a transitive action on m points, so a non-trivial map into S_m, which is solvable. Let [G : K] = q. Then [F : F ∩ K] = [FK : K] ≤ [G : K] ≤ 4. So F ≤ K, and K = F by order. □

## 4. The three pairs that need rule B\*

At these pairs S1, T6, T11S, SPLIT, B and T10 all fail:

| pair (n, F) | r | s on L(F, r) | T10 R |
|---|---|---|---|
| (20160, 20160#1) | 1 | 1301/1260 | 559/420 |
| (20160, 10080#1) | 2 | 1931/1260 | 559/420 |
| (30240, 10080#1) | 3 | 185/168 | 79/56 |

Theorem S cannot close them either: Lemma LB gives 23/16 > 1.

**(20160, 20160#1).** GAP identifies F = 20160#1 ≅ A5 × SL(2,7). Here r = 1, so G = F. F has 250 subgroup classes. Take E = {G}. Then s\*(F; E) = **76/105** < 1.

**(20160, 10080#1).** GAP identifies F = 10080#1 ≅ A5 × L3(2). Z(F) = 1, |Aut(F)| = 40320 and Out(F) ≅ C2 × C2. So G is one of four groups:

- F × C2;
- S5 × L3(2);
- A5 × PGL(2,7);
- the diagonal index-2 subgroup of S5 × PGL(2,7).

*Why these four.* Put C = C_G(F). Then C ∩ F = Z(F) = 1, so |C| divides [G : F] = 2. If |C| = 2, then G = F × C. If C = 1, G embeds in Aut(F) = S5 × PGL(2,7) and contains Inn(F) = F with index 2. Such subgroups are the preimages of the three subgroups of order 2 of Out(F). GAP confirms that the four groups are pairwise non-isomorphic and that each has perfect residuum ≅ F.

By Lemma U, F is the only subgroup of index 2. Theorem B of NONSOLVABLE20000.md, at (10080, 10080#1), says F has no distinct-index partition with at least 2 parts. So by Lemma I2 no part is a coset of F. Take E = {G, F}.

**(30240, 10080#1).** G/F ≅ C3. Put C = C_G(F). Again C ∩ F = 1. G/FC embeds in Out(F), of order 4, and 3 ∤ 4. So G = FC = F × C3. By Lemma U, F is the only subgroup of index 3. Lemma Iq with q = 3 and Theorem B at (10080, 10080#1) exclude a coset of F. Take E = {G, F}.

### The values of s\*

Exact values. Author and referee agree in every row.

| pair | G | classes | E | s\* | 1 − s\* |
|---|---|---|---|---|---|
| (20160, 20160#1) | A5 × SL(2,7) | 250 | {G} | 76/105 | 29/105 ≈ 0.276 |
| (20160, 10080#1) | F × C2 | 687 | {G, F} | 83/105 | 22/105 ≈ 0.210 |
| | S5 × L3(2) | 531 | {G, F} | 81/112 | 31/112 ≈ 0.277 |
| | A5 × PGL(2,7) | 328 | {G, F} | 26/35 | 9/35 ≈ 0.257 |
| | diagonal | 283 | {G, F} | 81/112 | 31/112 ≈ 0.277 |
| (30240, 10080#1) | F × C3 | 510 | {G, F} | 71/84 | 13/84 ≈ 0.155 |

Compatibility is needed. Without it, the s-value of the indices outside E is 1301/1260 > 1 for each of the five groups of order 20160, and 1159/1080 > 1 for F × C3.

### Second sources

- **Compatibility relation.** The author recomputed it with K replaced by a random conjugate for every pair (`hard3.g`, seed 20160). It is identical for the five groups of order 20160. The referee did the same for all six groups (`bstar_conj.log`): 0 disagreements.
- **Groups and lattices.** The referee built the six groups with other permutation representations (for example L3(2) on 8 points, and the diagonal group as (S5 × PGL(2,7)) ∩ A13). It recomputed all class counts: 250, 687, 531, 328, 283, 510. The author compared `ConjugacyClassesSubgroups` with `LatticeByCyclicExtension` for all six groups (`lattcheck.log`): equal. Both methods are GAP.
- **Search.** The author has two searches: a clique search (`hard.py`) and a DFS over index values (`hard_check.py`). The referee has one search with two modes, with and without a settled-index reduction (`bstar3.py`). On the control group S5 × S3, the referee's search agrees with a plain DFS (199/144, `bstar_ctrl.out`). All values agree.
- **A lattice-free check for 20160#1 = A5 × SL(2,7).** Let X be the subgroups that contain A5 × 1, and Y those that contain 1 × SL(2,7). If H ∈ X and K ∈ Y, then HK ⊇ (A5 × 1)(1 × SL(2,7)) = G. So by Lemma C a partition uses no X or no Y.
  - Take H in neither X nor Y. Let P₁, P₂ be its projections and N₁ = H ∩ (A5 × 1), N₂ = H ∩ (1 × SL(2,7)). By Goursat, P₁/N₁ ≅ P₂/N₂. If P₁ = A5, then this quotient is 1 or A5. A5 is not a section of SL(2,7), because 5 ∤ 336. So N₁ = A5 and H ∈ X. If P₂ = SL(2,7), the quotient is 1, L3(2) or SL(2,7). Only 1 divides 60, so H ∈ Y. Hence N₁ < A5 and P₂ < SL(2,7), and [G : H] = [A5 : N₁]·[SL(2,7) : P₂] ∈ Λ(A5)·Λ(SL(2,7)).
  - Subgroups in X have index in Λ(SL(2,7)). Subgroups in Y have index in Λ(A5).
  - Case "no Y": s(Λ(SL(2,7)) ∪ Λ(A5)Λ(SL(2,7))) = 367/630.
  - Case "no X": s(Λ(A5) ∪ Λ(A5)Λ(SL(2,7))) = 629/840.
  - Both are < 1. This uses only Λ(A5) = {5, 6, 10, 12, 15, 20, 30, 60} and Λ(SL(2,7)) = {7, 8, 14, 16, 21, 24, 28, 42, 48, 56, 84, 112, 168, 336}. A brute force over support families gives these values (`hard_check.out`). The X/Y/Z split of the actual lattice gives the same two values, by two s codes (`hard_hard.out`).

## 5. Order 40320 (not covered)

40320 is the smallest order not covered here. At n = 40320, these six pairs fail S1, T6, T11S, SPLIT and B (referee, `census_n40320.out`), and they fail Crit (referee, `t10_40320.out`):

| F | r | T10 R |
|---|---|---|
| 960#1, 960#2 | 42 | 5203/5040 |
| 10080#1 | 4 | 769/560 |
| 20160#1 | 2 | 769/560 |
| 20160#2, 20160#3 | 2 | 107/80 |

No argument here closes them. So Theorem N40319 stops at 40319.

*Author only (not refereed; census files above 40319 are not published here).* There are 4 perfect groups of order 40320. The referee's census does not include them. In the author's census at 40320, the census rules leave 8 pairs: the six above, (40320, 40320#1) with r = 1, and (40320, 1920#1) with r = 21. The author closes the last two: the first by rule B\* (s\* = 1339/1680, `hard_check.out`), the second by Lemma Iq with q = 3 and Theorem B at (13440, 1920#1). Neither is part of Theorem N40319.

## Scope notes (from the referee)

- **One software source.** The GAP perfect-groups library, `ConjugacyClassesSubgroups`, `LatticeByCyclicExtension` and `AutomorphismGroup`. The two lattice methods may share internal code.
- **T11S rests on the Lemma 12 constants.** Lemma 12 is a paper proof (MIXED.md; not in Lean). The referee did not rerun a brute-force Crit for T11S. The author's brute-force Crit covers 542 of the 545 pairs (§2).
- **Superset cores.** In the referee's census, 86 cores use Λ⁺(F). They close by S1 (36), SPLIT (46), T6 (2: 30720#11 and #22) and B (2).
- **T10 outside (\*).** 19 of the 39 T10 pairs have F without (\*): 960#i (12), 1920#i (6) and 14520#1 (1). Their largest R is 467/504. MIXED.md §2 proves Theorem 10 for any Λ_A ⊆ {5}, any Λ_B prime to 5 and any Λ_C, with no (\*). The census uses Λ_A = {5} ∩ Λ(F), Λ_B = the 5-free multiples of 6 in Λ(F), and Λ_C = the rest. The Lean statement `mixed_crit` ([lean/MixedFull.lean:4618](lean/MixedFull.lean#L4618)) has the hypotheses LA ⊆ {5}, LB coprime to 5, and every relative index in LA ∪ LB ∪ LC. It has no (\*) hypothesis. The referee checked this statement.
- **Rule B\* rests on six GAP lattices.** Without the four extensions of order 20160, the bound would be 20159. Without F × C3, it would be 30239. Only (20160, 20160#1) has the lattice-free check of §4.

## Limits

- **The bound stops at 40319**, because 40320 has six open pairs (§5).
- **Solvable groups are not covered.** All groups of order ≤ 5000 are HS by profile search ([README.md](../README.md)). Solvable groups above that follow from Menon's theorem, which is unrefereed.
- **Not Lean.** Lemmas C, DIV, Iq and U, rule B\*, and the per-group computations are on paper or in exact Python and GAP.

## Checks

| Check | Author (`nonsolvable40319/author/`) | Referee (`nonsolvable40319/referee/`, own code) |
|---|---|---|
| Lemmas C, Iq and rule B\* | this file | `verdict.yaml` (lemma_C, rule_Bstar, lemma_Iq) |
| Library complete; 90 perfect F | `perf1.g`, `perf1.log` | `perf1.g`, `perf1.log` |
| Λ(F) for \|F\| ≤ 20000 | `../../nonsolvable20000/referee/lat*.log` | same |
| Λ(F) for \|F\| > 20000 | `max1.g`, `latbody.g`, `lat1.g`, `lat2.g` and their `.log` files (`max2`, `lat3`, `lat4`: orders 40001..60000, not used for n ≤ 40319) | `perf1.log` (maximal indices), `lat_new.g`, `lat_new.log`, `lat_new2.g`, `lat_new2.log` |
| Classification of the 1371 pairs | `common2.py`, `census.py`, `census_20001_40000.out`, `census_40001_40319.out` | `common_ref.py`, `census.py`, `census_main.out` |
| S1, T6, SPLIT, second code | `verify.py`, `verify_20001_40000.out`, `verify_40001_40319.out` | `census_main.out` (own split search) |
| T11S by brute-force Crit | `t11x.py`, `t11x_20001_40000_0.out`, `t11x_20001_40000_1.out`, `t11x_40001_40319_0.out` | not rerun |
| T10, 39 pairs | `t10run.py`, `t10_*.out`, `t10_ctrl.out`; second codes `t10x.py`, `t10x.out`, `t10y.py`, `t10y_*.out` | `t10run.py`, `t10batch.py`, `t10_small.out`, `t10_r23.out`, `t10_big.out` |
| Control 6720..20000 | `census_6720_20000.out` | `census_ctrl.out` |
| Structure of the B\* groups | `hard.g`, `hard2.g`, `hard_hard.out`, `hard_hard2.out` | `struct.g`, `struct.log` |
| Compatibility relation | `dump.g`, `hard.g`, `hard.log`, `hard2.g`, `hard2.log`; random conjugates `hard3.g`, `hard3.log` | `bs1.g`–`bs6.g` with `bstar_body.g` and their `.log` files; `bstar_conj.g`, `bstar_conj.log` |
| Second lattice method | `lattcheck.g`, `lattcheck.log` | own group constructions (`bs*.g`) |
| s\* values | `hard.py`, `hard_hard.out`, `hard_hard2.out`; `hard_check.py`, `hard_check.out` | `bstar.py`, `bstar2.py`, `bstar3.py`, `bstar_E_1.out`–`bstar_E_6.out`, `bstar_Enocore_1.out`–`bstar_Enocore_6.out` |
| Search control | | `bs7.g`, `bs7.log`, `bstar_ctrl.py`, `bstar_ctrl.out` |
| 20160#1 without its lattice | `hard_hard.out`, `hard_check.out` | |
| Order 40320 | `hard4.g`, `hard4.log`, `hard_hard4.out` (40320#1 only) | `census_n40320.out`, `t10_40320.py`, `t10_40320.out` |

## Trust base

- Margolis–Schnabel Theorem A (all groups of order < 1440).
- F1 ([KZ]).
- [Sun] Theorem 3.1, through the census rules S1, T6, T10, T11 and Theorem S.
- The census rules with their own sources. Theorem 6, Theorem 10 and Theorem S are Lean-checked. S1 is Theorem S with one class; its constant comes from Lemma GP (paper). Lemma 12, Lemma X and Lemma J are paper proofs.
- Theorem B of NONSOLVABLE20000.md, at (10080, 10080#1).
- [Menon] Lemma 2.5 (weight of an up-set), only inside the inherited rules (for example MIXED.md Lemma 12; Lean form `DivisorWeight.W_up_heads`). Menon's main theorem is not used.
- [GAP] with the perfect-groups library, subgroup lattices and `AutomorphismGroup`.
- Python 3, standard library, exact `Fraction` arithmetic.

## Reproduce

From `nonsolvable40319/referee/` (GAP 4 and Python 3). Run each command from that folder; all paths are relative.

```sh
gap -q -b perf1.g                     # library check, maximal indices -> perf1.log
gap -q -b lat_new.g; gap -q -b lat_new2.g   # lattices of 20160#1-3, 21600#1
gap -q -b struct.g                    # the four F.2 groups and F x C3 -> struct.log
for i in 1 2 3 4 5 6 7; do gap -q -b bs$i.g; done   # classes and HK = G pairs -> bs*.log
gap -q -b bstar_conj.g                # random-conjugate check -> bstar_conj.log
python3 -B census.py 20001 40319 main # -> census_main.out (and census_main.pkl)
python3 -B census.py 6720 20000 ctrl  # -> census_ctrl.out
python3 -B census.py 40320 40320 n40320
python3 -B t10batch.py 3 3 r23        # T10 by up-set count; windows inferred from the outputs
python3 -B t10batch.py 4 400 small
python3 -B t10batch.py 401 1000 big
python3 -B t10_40320.py               # -> t10_40320.out
python3 -B bstar3.py 1 2 3 4 5 6; python3 -B bstar3.py 1 2 3 4 5 6 nocore
python3 -B bstar_ctrl.py              # -> bstar_ctrl.out
```

`census.py` must run first: `t10batch.py` and `t10_40320.py` read `census_main.pkl`. `common_ref.py` reads the lattice logs of `../../nonsolvable20000/referee/`, and `census.py` reads `../../nonsolvable/data/certs.yaml`, as data only.

From `nonsolvable40319/author/`:

```sh
for f in perf1 max1 max2 lat1; do gap -q -b $f.g; done
gap -q -b lat2.g                      # stop it after 21504#4 (see below)
gap -q -b lat3.g; gap -q -b lat4.g    # orders 40001..60000; not used for n <= 40319
python3 -B census.py 20001 40000; python3 -B census.py 40001 40319; python3 -B census.py 6720 20000
python3 -B verify.py 20001_40000; python3 -B verify.py 40001_40319
python3 -B t11x.py 20001_40000 0 2; python3 -B t11x.py 20001_40000 1 2; python3 -B t11x.py 40001_40319 0 1
python3 -B t10run.py ctrl
python3 -B t10run.py 20160 21120 22680 23400 24960 26880 27720 29040
python3 -B t10run.py 25200 30240 37800 39600
python3 -B t10run.py 30600 32640 32760 34200 35280 36480
python3 -B t10run.py 25200 chunk 0 1; python3 -B t10run.py 30240 37800 chunk 0 1; python3 -B t10run.py 39600 chunk 0 1
python3 -B t10x.py                    # -> t10x.out
python3 -B t10y.py N F r              # the 7 pairs named in t10y_*.out
for f in hard hard2 hard3 hard4 lattcheck; do gap -q -b $f.g; done
python3 -B hard.py; python3 -B hard.py hard2.log; python3 -B hard.py hard4.log; python3 -B hard_check.py
```

`lat2.g` computes 21504#1–4 and did not finish 21504#5 in 9 minutes. Stop it there. So `lat2.log` is partial by design and has no DONE line, and the census uses Λ⁺ for 21504#5–22. `census_20001_40000.out` was made before `max2`, `lat3` and `lat4` existed, so its line 1 says 191 known cores; a rerun says 242. No pair changes, because the extra cores have order > 40000. `common2.py` reads `max2.log` in every run. It also reads `../../nonsolvable20000/referee/lat*.log` and `../../nonsolvable/data/certs.yaml` as data only.

## References

Full list: [SHELL.md](SHELL.md#references).

- [HS] M. Herzog and J. Schönheim, Research problem no. 9, Canad. Math. Bull. 17 (1974), 150.
- [KZ] I. Korec and Š. Znám, On disjoint covering of groups by their cosets, Math. Slovaca 27 (1977), 3–7 (fact F1).
- [Sun] Z.-W. Sun, On the Herzog–Schönheim conjecture for uniform covers of groups, J. Algebra 273 (2004), 153–175. [arXiv:math/0306099](https://arxiv.org/abs/math/0306099)
- [MS] L. Margolis and O. Schnabel, The Herzog–Schönheim conjecture for small groups and harmonic subgroups, Beitr. Algebra Geom. 60 (2019), 399–418. [arXiv:1803.03569](https://arxiv.org/abs/1803.03569)
- [Menon] M. Menon, The Herzog–Schönheim conjecture for solvable groups, preprint (unrefereed), arXiv:2611.11002v1, 7 Nov 2026. [arXiv:2611.11002](https://arxiv.org/abs/2611.11002). Lean source: github.com/Jostamon/erdos274-hs-solvable.
- [GAP] The GAP Group, GAP – Groups, Algorithms, and Programming, version 4. https://www.gap-system.org
