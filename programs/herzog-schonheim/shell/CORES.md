# Herzog–Schönheim: a shell theorem for simple cores of order ≤ 20160

*Status:* paper proofs plus exact computations. The referee was a non-author agent inside the project: own proofs of Theorem S, Lemma GP and Lemma C, own code for every constant, and a GAP falsification run. Theorem S itself is Lean-checked (§8); no row of `table.yaml` is instantiated in Lean. The tests check the inequalities only, not actual distinct-index partitions (none occur at the tested orders). Scripts and logs are in [cores/](cores/) (Python 3 standard library and GAP 4; run from that folder).

## Main statement

Let G be finite with F = G^(∞) a nonabelian simple group of order <= 20160 other than A5, or a perfect central cover of one, and let Pi_{primes(|G|)}·c(F) <= 1 with c(F) from table.yaml. This holds in particular when primes(|G/F|) ⊆ primes(|F|), or (for c·Pi < 1) when S2's sigma condition holds. A5 and SL(2,5) need primes(|G|) ⊆ {2,3,5} (Theorem 6). Then every part of every distinct-index coset partition of G contains F. Hence (i) no coset partition with trivial common core has distinct indices (unconditional); (ii) G is HS if [G:F] < 1440 (Margolis–Schnabel); (iii) G is HS for all [G:F] if Menon's solvable theorem holds (unrefereed). Theorem S is Lean-checked as an implication. The row constants (Lemma GP instances) and Lemma C are paper proofs plus exact computation.

**Scope.** The condition is Π_{primes(|G|)}·c(F) ≤ 1. It holds when primes(|G/F|) ⊆ primes(|F|), because every row has c·Π_{primes(|F|)} ≤ 1, or under Corollary S2. It does **not** hold for every solvable Q = G/F: a prime of |Q| outside primes(|F|) multiplies Π by p/(p − 1). A5, A6 and their covers (SL(2,5), SL(2,9), 3.A6, 6.A6) sit at cΠ = 1, so they allow no extra prime, and S2 gives nothing for them. Below, "uniform" (the `verdict` column of `table.yaml`) means only c·Π_{primes(|F|)} ≤ 1; the theorem then needs this scope condition.

What is new:

- A5 needs the class split of Theorem 6 ([SHELL.md](SHELL.md)). Every other row closes with a **single class** (no fibre separation). A6 and its covers reach exactly 1 and use the strictness step. The other 18 rows are strictly below 1.
- Compared with the plain product-chain bound (Lemma GP (b); Lean: `ShellCore.W_iUnion_shift_add` in `lean/K235Full.lean`):
  - A8 (61/64; the chain gives 1.028);
  - A6 by one class (4/15; the chain gives 1.125);
  - sharper constants for the rows marked "exact" in `table.yaml`.
- One theorem (Theorem S) covers Theorem 6 (K = 2) and the single-class rows (K = 0). Corollary S2 gives thresholds for extra primes. Lemma C transfers the rows to perfect central covers.
- The class-split search was not automated, because no row needed a new split. The search that was automated is the ordered-partition search inside one class (Lemma GP). The A5 split is the one from SHELL.md.

Notation as in SHELL.md §2. G is finite, F ⊴ G, and Q = G/F is solvable of order r. A coset partition G = ⊔ g_iH_i has pairwise distinct indices d_i = h_i·l_i, where h_i = [G : H_iF] and l_i = [F : H_i ∩ F]. J = {i : l_i > 1}, X_i ⊆ Q is the image of part i, T = ⋃_{i∈J} X_i, and ν = Σ_{i∈J} 1/d_i = |T|/r. P is a finite set of primes containing every prime divisor of |G|, Π = Π_P = ∏_{p∈P} p/(p−1), v(n) ∈ ℕ^P is the exponent vector, w(a) = ∏ p^{−a_p}, W(E) = Σ_{a∈E} w(a), and E + s is a shift. Λ(F) is the set of proper subgroup indices of F (> 1).

## 1. Statements

**Data (a class split).** A partition Λ(F) = Λ_0 ⊔ Λ_1 ⊔ … ⊔ Λ_K (class 0 is *generic*; K = 0 is allowed), and finite *shift sets* Σ_k ⊆ ℕ^P such that every λ ∈ Λ_k has v(λ) ≥ s for some s ∈ Σ_k. Constants c_0, c_1, …, c_K ≥ 0 such that:

- **(LSB)** for every up-set U ⊆ ℕ^P and all up-sets E_1, …, E_K ⊆ U,
  W( ⋃_{s∈Σ_0}(U + s) ∪ ⋃_{k≥1} ⋃_{s∈Σ_k}(E_k + s) ) ≤ c_0·W(U) + Σ_{k≥1} c_k·W(E_k);
- **(γ)** γ = max Σ_{k∈S} c_k over the sets S ⊆ {1..K} that admit pairwise non-coprime representatives λ_k ∈ Λ_k (k ∈ S). (γ = 0 when K = 0.)

**Theorem S (shell theorem; Lean: `ShellGen.shell_general`).** If Π·(c_0 + γ) ≤ 1, every part of every coset partition of G with pairwise distinct indices contains F.

**Corollary S1 (single class; Lean: `ShellGen.shell_single`).** Let M(F) be the divisibility-minimal elements of Λ(F) and c(F) = GP(M(F)) the grouped-peel constant of Lemma GP. If c(F)·Π_P ≤ 1, with P = primes(|G|), the conclusion of Theorem S holds. (Take K = 0, Λ_0 = Λ(F), Σ_0 = v(M(F)), c_0 = c(F).) The Lean statement takes the LSB as a hypothesis; Lemma GP, which supplies it, is a paper proof.

**Corollary S2 (mixed quotients).** Write r = r_0·m, with r_0 the P(F)-part of r, P(F) = primes(|F|), and gcd(m, |F|) = 1. If c(F)·Π_{P(F)}·σ(m)/m < 1, the conclusion holds. This depends only on M(F) and P(F). It gives nothing when c(F)·Π_{P(F)} = 1 (A5, A6 and their covers).

*Refinement (simple rows only).* Let S = primes(r_0), and split each λ ∈ Λ(F) as λ = t·s, with t the S′-part and s the S-part. Put Σ_t = {s : t·s ∈ Λ(F)} and c_S(F) = Π_S·Σ_t (1/t)·GP(Σ_t). Then c_S(F)·σ(m)/m < 1 suffices. Here c_S depends on all of Λ(F), so it does not transfer by Lemma C. It was computed only for the 20 simple rows (`cores/mixed.log`), where max_S c_S = c(F)Π_{P(F)}.

**Corollary S3 (HS).** Let G and F be as in the main statement, with the scope condition. Then (i)–(iii) of the main statement hold. The proof is that of SHELL.md corollaries (i)–(iii), word for word. In Lean, (i) exists only for the {2,3,5} case of Theorem 6 (`K235.k235_subcase`); for the rows here, (i) is a paper deduction from Theorem S.

**Lemma C (Frattini covers).** Let F̃ be a finite group and N ≤ Φ(F̃). Then M(F̃) = M(F̃/N) and primes(|F̃|) = primes(|F̃/N|). So c(F̃) = c(F̃/N), Π is unchanged, and Corollary S1 and Corollary S2 (main form, not the refinement) transfer from F̃/N to F̃. Every central subgroup N of a perfect F̃ lies in Φ(F̃).

## 2. Lemmas

F1 (coprime subgroups), F2 (fibre pieces) and F3 (Sun's bound in Q, W(↑{v(h_i) : i ∈ I}) ≤ (Π/r)·|⋃_{i∈I} X_i|, and |T| = rν) are as in SHELL.md §2. Lemma 2 (W((E + a) ∖ (E + a + b)) = w(a)(1 − w(b))W(E) for up-closed E) is as in SHELL.md §3.

**Lemma FC (fibre compatibility).** If two non-universal parts i ≠ j meet the same fibre yF, then gcd(l_i, l_j) > 1.

*Proof.* By F2, after left multiplication by y⁻¹ the two pieces are disjoint left cosets of H_i ∩ F and H_j ∩ F in F. If the indices were coprime, F1 would make the cosets meet. (Lean: `Mixed.fibre_sep_coprime`.) □

**Lemma GP (grouped peel).** Let Σ ⊆ ℕ^P be finite and U ⊆ ℕ^P up-closed. Define GP(Σ) recursively as the least of:

- (a) 1, if 0 ∈ Σ;
- (b) 1 − ∏_{s∈Σ}(1 − w(s)) (product chain);
- (c) for every ordered partition Σ = B_1 ⊔ … ⊔ B_k with k ≥ 2: Σ_b w(g_b)·GP(B_b − g_b)·κ_b. Here g_b = min B_b is the coordinatewise minimum (the gcd), κ_1 = 1, and for b ≥ 2, κ_b = 1 − max_{t ∈ B_1∪…∪B_{b−1}} w(max(g_b, t) − g_b);
- (d) w(g)·GP(Σ − g) with g = min Σ, only when g ≠ 0 (the case k = 1 of (c)).

Then W(⋃_{s∈Σ}(U + s)) ≤ GP(Σ)·W(U).

*Proof.* Induction on the recursion.

- (a) The union is contained in U.
- (b) This is the product chain bound (MIXED.md Lemma 12 step 3; Lean `ShellCore.W_iUnion_shift_add`).
- (c), (d) Put X_b = ⋃_{s∈B_b}(U + s) = (⋃_{s∈B_b}(U + (s − g_b))) + g_b. By induction, W(X_b) ≤ w(g_b)·GP(B_b − g_b)·W(U).
  - X_b is up-closed, because U is.
  - For b ≥ 2 and an earlier shift t, put e = max(g_b, t) − g_b. Then X_b + e ⊆ U + g_b + e ⊆ U + t ⊆ X_{b′} for the earlier block b′ that contains t, because U + (g_b + e) = (U + (g_b + e − t)) + t and U is up-closed.
  - Hence X_b ∖ ⋃_{b′<b} X_{b′} ⊆ X_b ∖ (X_b + e). By Lemma 2 (with a = 0), this set has weight (1 − w(e))·W(X_b).
  - Choose t to maximise w(e), and sum over b. □

In integer form, w(max(g, t) − g) = g/lcm(g, t). For U = ℕ^P the left side is Π·dens(⋃_{s∈Σ} sℤ). So GP(Σ) ≥ dens(Σ), the full-configuration value, and GP(Σ) = dens(Σ) whenever |Σ| ≤ 2 (factor the gcd, then use (b)). Lemma 1 and Lemma 3′ of SHELL.md are the instances Σ = {e_p, e_q} and Σ = {6, 10, 15}. The latter gives [6 | 10(1−1/3) | 15(1−1/2)] = 1/6 + 1/15 + 1/30 = 4/15.

The constants of Lemma GP do not depend on Q: the LSB holds for every up-set U ⊆ ℕ^P, and Sun's bound (F3) holds for every solvable Q. The only dependence on Q is through Π over primes(|G|).

## 3. Proof of Theorem S

Suppose J ≠ ∅. Put:

- U = ↑{v(h_i) : i ∈ J};
- E_k = ↑{v(h_i) : i ∈ J, l_i ∈ Λ_k} for k ≥ 1, and Ω_k = ⋃_{i∈J, l_i∈Λ_k} X_i;
- K = ⋃_{s∈Σ_0}(U + s) ∪ ⋃_{k≥1}⋃_{s∈Σ_k}(E_k + s).

The E_k are up-sets contained in U.

1. **Index vectors lie in the shell.** Let i ∈ J with l_i ∈ Λ_k, and choose s ∈ Σ_k with s ≤ v(l_i); this is possible because l_i | |G| is P-smooth. Then v(d_i) = v(h_i) + s + (v(l_i) − s) ∈ E_k + s, or ∈ U + s when k = 0, because these sets are up-closed. So V = {v(d_i) : i ∈ J} ⊆ K.
2. **Strict step.** The d_i are distinct, so W(V) = ν. Take i₀ ∈ J in class k and s ∈ Σ_k. Then K ⊇ E_k + s (or U + s) ∋ v(h_{i₀}) + s + N·e_p for every N. This set is infinite and V is finite, so ν < W(K). (This is the strictness step of `K235.k235`, with v10 replaced by s.)
3. **LSB.** W(K) ≤ c_0·W(U) + Σ_k c_k·W(E_k).
4. **Sun.** By F3, W(U) ≤ Πν and W(E_k) ≤ (Π/r)·|Ω_k|.
5. **Fibre count.** Σ_k c_k|Ω_k| = Σ_{y∈T} Σ_{k∈S(y)} c_k, where S(y) = {k ≥ 1 : y ∈ Ω_k}. For k ∈ S(y), pick a part i_k ∈ J of class k with y ∈ X_{i_k}. Parts of different classes are different, so by Lemma FC the λ_k = l_{i_k} are pairwise non-coprime representatives, and Σ_{k∈S(y)} c_k ≤ γ. Hence Σ_k c_k|Ω_k| ≤ γ|T| = γrν. (Lean: `ShellGen.fibre_count`.)
6. **Contradiction.** ν < W(K) ≤ Π·c_0·ν + Π·γ·ν ≤ ν.

So J = ∅. □

Remarks.

- Distinctness is used only in step 2. If Π(c_0 + γ) < 1, step 2 needs only ν ≤ W(K) (no strictness).
- P may contain primes not dividing |F|. The constants of Lemma GP do not depend on P, because the shifts have no coordinates there. So Corollary S1 holds for any Q with Π_{primes(|G|)}·c(F) ≤ 1, and for no wider class of Q by this argument.
- K = 0 with the plain product-chain constant needs only the chain bound `ShellCore.W_iUnion_shift_add` as its LSB. Theorem 6 is K = 2 (below); in Lean it is the separate theorem `K235.k235` ({2,3,5}-smooth |G|), not an instance of `shell_general`.

## 4. Instances

**Theorem 6 (A5, SL(2,5); class split; needs primes(|G|) ⊆ {2,3,5}).**

- Classes: Λ_0 = {10, 15, 20, 30, 60} with Σ_0 = {10, 15}; Λ_1 = {5} with Σ_1 = {5}; Λ_2 = {6, 12} with Σ_2 = {6}.
- LSB = SHELL.md Lemma 3: c_0 = 2/15, c_1 = 1/10, c_2 = 2/15.
- 5 and 6 are coprime, so γ = max(1/10, 2/15) = 2/15.
- Π(c_0 + γ) = (15/4)(4/15) = 1. So no extra prime is allowed.
- A single class cannot work for A5: dens{5, 6}·Π = 5/4 > 1 is attained at U = ℕ^P.

**Single class (all other rows).** Λ(F) = Λ_0, Σ_0 = v(M(F)), and c_0 = GP(M(F)). `cores/consts.py` searches all ordered partitions of M(F) (|M| ≤ 4) and prints the minimising certificate. Two certificates in full:

- **A8.** M = {8, 15, 28, 35}, Π = 35/8. The certificate is [8 | 28(1−1/2) | 5·chain{3,7}(1−1/8)]:
  - block {8}: 1/8;
  - block {28}: lcm(28, 8)/28 = 2, so (1/28)(1/2) = 1/56;
  - block {15, 35} = 5·{3, 7}: chain{3,7} = 1 − (2/3)(6/7) = 3/7. Then lcm(5, 8)/5 = 8, which beats lcm(5, 28)/5 = 28. So (1/5)(3/7)(7/8) = 3/40;
  - total c = 1/8 + 1/56 + 3/40 = 61/280, and cΠ = 61/64 < 1.
  - The chain gives 47/200·Π = 1.028, and the full configuration gives dens·Π = 15/16. The gap 61/64 − 15/16 = 1/64 is the price of the single-max step in (c).
- **A6.** [6 | 10(1−1/3) | 15(1−1/2)] = 4/15 and Π = 15/4, so cΠ = 1. Theorem S applies with equality, so no extra prime is allowed. So A6, SL(2,9), 3.A6 and 6.A6 need no class split (SHELL.md used Lemma 3′, which is this computation).

**PSL(2,27)**: [351 | 819(1−1/3) | 14·chain{2,27}(1−1/117)] = 893/22113 and cΠ = 893/5832 ≈ 0.153, against dens·Π = 11/72 ≈ 0.1528. Every other row has GP = dens (marked "exact"): its constant is the best possible single-class constant.

The rows of `table.yaml` (F, P, Π, M, c, cΠ, chain·Π, lower = dens·Π, certificate, σ-threshold). Π is over primes(|F|); with an extra prime p in |G/F|, multiply cΠ by p/(p − 1).

| F | Π | M | c | cΠ | note |
|---|---|---|---|---|---|
| A5 | 15/4 | 5, 6 | 2/15 + 2/15 (split) | 1 | Theorem 6; no extra prime |
| PSL(2,7) | 7/2 | 7, 8 | 1/4 | 7/8 | chain, exact |
| A6 | 15/4 | 6, 10, 15 | 4/15 | 1 | equality, strictness; no extra prime |
| PSL(2,8) | 7/2 | 9, 28 | 1/7 | 1/2 | exact |
| PSL(2,11) | 33/8 | 11, 12 | 1/6 | 11/16 | exact |
| PSL(2,13) | 91/24 | 14, 78, 91 | 8/91 | 1/3 | exact |
| PSL(2,17) | 51/16 | 18, 102, 136, 153 | 43/612 | 43/192 | exact |
| A7 | 35/8 | 7, 15 | 1/5 | 7/8 | exact |
| PSL(2,19) | 95/24 | 20, 57, 190 | 13/190 | 13/48 | exact |
| PSL(2,16) | 255/64 | 17, 120 | 1/15 | 17/64 | exact |
| PSL(3,3) | 13/4 | 13, 144 | 1/12 | 13/48 | exact |
| PSU(3,3) | 7/2 | 28, 36, 63 | 1/14 | 1/4 | exact |
| PSL(2,23) | 69/20 | 24, 253, 276 | 13/276 | 13/80 | exact |
| PSL(2,25) | 65/16 | 26, 65, 300 | 16/325 | 1/5 | exact |
| M11 | 33/8 | 11, 12 | 1/6 | 11/16 | exact |
| PSL(2,27) | 91/24 | 28, 351, 378, 819 | 893/22113 | 0.1531 | gap 0.0003 |
| PSL(2,29) | 145/32 | 30, 203, 435 | 17/435 | 17/96 | exact |
| PSL(2,31) | 31/8 | 32, 248, 465, 620 | 91/2480 | 91/640 | exact |
| A8 | 35/8 | 8, 15, 28, 35 | 61/280 | 61/64 | grouped peel needed |
| PSL(3,4) | 35/8 | 21, 56, 120 | 1/15 | 7/24 | exact |

Check of the list against GAP: `AllSmallNonabelianSimpleGroups([1..20160])` returns exactly these 20 groups (`cores/idx.log`).

## 5. Covers (Lemma C)

*Proof of Lemma C.*

- **Maximal subgroups.** Every maximal subgroup of F̃ contains Φ(F̃) ⊇ N. So the maximal subgroups of F̃ are the preimages of those of F̃/N, with the same indices.
- **Minimal indices.** Every proper index is a multiple of a maximal index. So M(F̃), the set of divisibility-minimal proper indices, is the set of minimal maximal indices, and the same holds for F̃/N.
- **Primes.** By Gaschütz, every prime dividing |Φ(F̃)| divides |F̃/Φ(F̃)|. So primes(|F̃|) = primes(|F̃/N|).
- **Central subgroups.** If N is central and M is maximal with N ⊄ M, then F̃ = MN. So M ⊴ F̃, and F̃/M ≅ N/(N ∩ M) is abelian and nontrivial. A perfect F̃ has no such M. □

Lemma C does not touch partitions: Theorem S is applied to F̃ directly, and its inputs (M and the primes) are unchanged.

Consequences.

- Every perfect central extension of a row other than A5 passes with the same certificate and the same scope condition. Among these are SL(2,q) for odd q in the table, 2.A7, 3.A7, 6.A7, 6.A6, SL(2,29), SL(2,31), 2.A8, and all covers of PSL(3,4) (multiplier 3 × 4²). SL(2,5) is covered by SHELL.md (\*) and Theorem 6, not by Lemma C.
- GAP check (`cores/perf.log`, `cores/perf_consts.log`): the perfect-groups library up to order 20160 has 106 groups. Every central extension of a row in it has the predicted M. The scan also gives M = {7, 8} and cΠ = 7/8 for all 16 perfect groups with F/Rad(F) ≅ L3(2) of orders 1344 to 16464 (radical of order 8 to 64, or 98), split or not. Those were computed directly, not by Lemma C.
- Perfect groups that fail a single class: those over A5 (they need Theorem 6, and (\*) fails for M ∋ 16 or 81), 2⁴:A6 (M = {6, 10, 15, 16}, 9/8), and A5 × L3(2) (17/8). They are not covered here.

## 6. Mixed quotients (Corollary S2)

*Proof.* As MIXED.md Theorem 11, with one class. Put c′ = c(F)·Π_{P(F)}.

1. **Slices.** Div(r) = Div(r_0) × Div(m). The shell Sh(U) = Λ(F)·U, for an up-set U ⊆ Div(r), is covered by ⋃_{b|m} b·Sh(U_b) (Lean: `Mixed.shell_subset`). So W(Sh(U)) ≤ Σ_b W(Sh(U_b))/b.
2. **LSB on Div(r_0).** Lift U_0 to Û = ↑v(U_0) ⊆ ℕ^{P(F)}. Every λ is a multiple of some μ ∈ M(F), so Λ(F)·U_0 ⊆ ⋃_{μ∈M}(Û + v(μ)), read as integers. By Lemma GP and Menon's Lemma 2.5 (valid for the prime set P(F) ⊇ primes(r_0)), W(Sh(U_0)) ≤ GP(M)·W(Û) = c′·π_{r_0}(U_0).
3. **Lemma H.** f(b) = c′·π_{r_0}(U_b) is increasing in b. By Lemma H, W(Sh(U)) ≤ (σ(m)/m)·c′·π_r(U).
4. **Sun and distinctness.** Sun (count form) gives π_r(U) ≤ ν. Distinctness gives ν ≤ W(Sh(U)). So ν ≤ (σ(m)/m)·c′·ν < ν unless ν = 0. □

*Refinement.* For c_S with S = primes(r_0), step 2 instead lifts to ℕ^S and splits Λ(F)·U_0 by the S′-part t of λ. Different t give disjoint sets, and slice t lies in ⋃_{s∈Σ_t}(Û + v(s)). This gives W(Sh(U_0)) ≤ Σ_t (1/t)·GP(Σ_t)·W_S(Û) = c_S·π_{r_0}(U_0).

The thresholds 1/(cΠ) on σ(m)/m are in `table.yaml` (`sigma_thr`). There is none for A5, A6 and their covers (cΠ = 1). Examples:

- PSL(2,7) and A7: σ(m)/m < 8/7, for example m = 11, 13 or any prime ≥ 11.
- PSL(2,8): σ(m)/m < 2. This holds for every m with at most four prime factors ≥ 5 that are coprime to |F|, for example 5·11·13·17.
- PSL(2,13): σ(m)/m < 3.
- A8: σ(m)/m < 64/61, so primes m ≥ 23.

Smaller S give better constants. For example c_∅(PSL(2,7)) = 11/21, which settles r = 5^k for PSL(2,7). See `cores/mixed.log`. In Lean, `Mixed.crit_of_lsb` and `Mixed.mixed_crit` already hold for any Λ with LA = LB = ∅ and any coprime r_0, m. Only the LSB on Div(r_0) must be supplied; it is not supplied in Lean for any row.

## 7. Tests

All tests check the inequalities only. Distinct-index partitions do not occur at the tested orders, so the conclusion of Theorem S is not tested directly. Groups below order 1440 are HS by Margolis–Schnabel anyway.

- **Lemma GP, falsification** (`cores/gptest.py`, seed 274, 400 trials; `cores/gptest.log`).
  - Setup: 400 random up-sets U = ↑(1 to 5 heads) in ℕ^{P(F)} for each of the 20 rows. The weights are exact, via densities over the divisors of the lcm.
  - Result: W(U ⊕ M) ≤ GP(M)·W(U) had 0 failures. The largest ratio equals dens(M) in every row (attained at principal U). This also gives no counterexample to the stronger, unproved bound with dens in place of GP.
- **Random coset partitions** (`cores/parttest.g`, seed 2744, and `cores/parttest2.g`, seed 9274, which reads `cores/ptlib.g`; GAP 4, `-o 3g`; logs `cores/parttest.log`, `cores/parttest2.log`; indices may repeat).
  - Theorem S groups: PSL(2,7) × C2, C3, C4, C6, C7, S3 and A4; PSL(2,8) × C2 (two seeds) and C3; PSL(2,11) × C2; PSL(2,13) × C2; A7 × C2; A8 × C2 and C3. In total 780 partitions and 3,060 fibre checks.
  - Theorem S checks:
    - class membership (every l_i > 1 is a multiple of some m ∈ M);
    - the fibre identity Σ 1/l = 1;
    - Lemma FC on every fibre;
    - |T| = rν and Sun (dens{h_i} ≤ |T|/r);
    - Lemma GP on the realised U (dens{h_i·m} ≤ GP·dens{h_i});
    - V ⊆ K by weight, and the chain W(K) ≤ Π·GP·ν.
  - Corollary S2 groups (290 partitions): PSL(2,8) × C5 and C10; PSL(2,7) × C5, C10 and C15; PSL(2,13) × C5. Checks: Sun (count form), V ⊆ Sh, and W(Sh) ≤ (σ(m)/m)·c_S·π_r(U).
  - Result: **0 failures**. The maximum of W(K)/ν equals Π·dens(M) in every group (7/8, 1/2, 11/16, 1/3, and 15/16 for A8). So the generator reaches the full configuration.
- **Referee's independent checks** (own code; not shipped here).
  - Every M set and every c in `table.yaml` recomputed: GAP tables of marks for all 20 rows (and SL(2,5), SL(2,7), 2.A7), an own exact GP recursion, and a parser of `table.yaml` (P, Π, c, cΠ, chain·Π, low, sigma_thr agree on 20/20 rows). M checked in GAP for SL(2,q), q = 7..31, 3.A6, 6.A6, 2.A7, 3.A7, 6.A7, 2.A8 and covers of L3(4).
  - Lemma GP: 46,500 hill-climbed head sets (A8, PSL(2,27), PSL(2,7), A6, PSL(2,31)), 0 violations.
  - Theorem S inequalities: own refinement generator (random, intersection and maximal subgroups) over PSL(2,7) × S3, PSL(2,7) × A4, A7 × S3, M11 × S3, PSL(2,13) × (C7⋊C3), PSL(2,8) × (C7⋊C3), SL(2,7) × S3, 2.A7 × C2 and A8 × S3: 1,650 partitions, 9,619 fibres, 0 failures. No distinct-index partition arose.

**Reproduce** (from `cores/`):

- `python3 -B consts.py` prints `consts.log` (reads `idx.log`).
- `python3 -B make_table.py` writes `table.yaml` in `cores/`, byte-identical to `../table.yaml`.
- `python3 -B mixed.py simple` prints `mixed.log`; `python3 -B mixed.py perf` prints `perf_consts.log`.
- `python3 -B gptest.py 274 400` prints `gptest.log`.
- `gap -o 3g idx.g`, `perf.g`, `parttest.g`, `parttest2.g` give `idx.log`, `perf.log`, `parttest.log`, `parttest2.log` (GAP 4; `perf.g` needs the perfect-groups library; `idx.log` and `perf.log` are the inputs of the Python scripts).

## 8. Lean

**What is in Lean.** Theorem S itself: `ShellGen.shell_general`, and its single-class case `ShellGen.shell_single`, in [lean/ShellGen.lean](lean/ShellGen.lean). No `sorry`, and only the standard axioms. Both take the LSB and γ as hypotheses, so they are implications.

**What is not in Lean.** No row of `table.yaml` is instantiated in Lean. The grouped-peel constants (Lemma GP, in general and for each M, including A8's 61/280 and A6's 4/15 in ShellGen form) and Lemma C are paper proofs only, as are the GAP tables and the Corollary S2 instances.

`lean/ShellGen.lean` is `lean/MixedFull.lean` verbatim (its lines 6–4968) plus a new part (namespace `ShellGen`, about 280 lines). It imports only Mathlib. Pins as in [lean/README.md](lean/README.md): Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, host project google-deepmind/formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Build:

```sh
cd formal-conjectures
lake env lean /path/to/ShellGen.lean
```

Result (`lean/build.log`, paths shortened; about 11 s wall time once Mathlib is built): 0 errors, no `sorry`; the warnings are deprecation and linter notices only. The last two lines:

```
'ShellGen.shell_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShellGen.shell_single' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **`ShellGen.shell_general` (Theorem S).** It generalises `K235.k235`. Its hypotheses are:
  - G/F solvable;
  - a prime family `q : ι → ℕ` (injective, prime) with |G| q-smooth;
  - a finite `Λ ∋ H.relIndex F` for every H ⊉ F;
  - a class map `cls : ℕ → Option (Fin K)`, with `none` the generic class;
  - shift sets `S0`, `Sk` covering every λ ∈ Λ of their class;
  - `hLSB` (the LSB for all up-sets E_k ⊆ U);
  - `hγ` (Σ_{k∈S} c_k ≤ γ over pairwise non-coprime representatives in Λ);
  - `PiN q * (c0 + γ) ≤ 1`;
  - distinct indices.

  Conclusion: `∀ i, F ≤ P.parts i`.
- **`ShellGen.fibre_count`.** This is §3 step 5, proved from `Mixed.fibre_sep_coprime`.
- **`ShellGen.shell_single`.** This is Corollary S1, the case K = 0, with the LSB for one up-set as a hypothesis.
- **Reuse.** Sun (`ShellCore.W_up_heads_family_le'` and `W_up_heads_nonUniv_le'`), injectivity and weights (`SevenJoin.*`), the strictness lemma (`ExpWeight.sum_add_weight_le_W_of_injOn`), and up-set shifts (`ApexCharging.*`).
- **Related, separate theorems.** `K235.k235` (Theorem 6) and `K235.k235_subcase` (its trivial-core form) are in `lean/K235Full.lean`; they are not derived from `shell_general`. The product-chain LSB `ShellCore.W_iUnion_shift_add` is in Lean, but it is not plugged into `shell_single` for any row.

The file contains Menon's Apache-2.0 code through `MixedFull.lean`; see the file header, `lean/NOTICE` and `lean/LICENSE`.

## 9. Open

- The single-class constants for A8 and PSL(2,27) are above dens (gaps 1/64 and about 3·10⁻⁴). The dens-bound conjecture W(U + M) ≤ dens(M)·W(U) for all up-sets U is unproved; no counterexample was found.
- The class-split search is not automated.
- No Lean instance of `shell_single` for any row. For the 17 rows with chain·Π < 1 the needed LSB is the chain bound, so an instance would plug `ShellCore.W_iUnion_shift_add` into `shell_single` (not done). A8 needs a Lean proof of the grouped peel.

## References

Full list: [SHELL.md](SHELL.md#references). "Menon x.y" refers to:

- [Menon] M. Menon, The Herzog–Schönheim conjecture for solvable groups, preprint (unrefereed), arXiv:2611.11002v1, 7 Nov 2026. [arXiv:2611.11002](https://arxiv.org/abs/2611.11002). Lean source: github.com/Jostamon/erdos274-hs-solvable.
