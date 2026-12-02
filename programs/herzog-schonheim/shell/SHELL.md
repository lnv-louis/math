# Herzog–Schönheim over a {2,3,5}-smooth shell

This is a proof and a Lean 4 check of a case of Erdős Problem #274 (the Herzog–Schönheim conjecture). It covers groups whose solvable residual has a suitable set of subgroup indices, and whose order has no prime factor other than 2, 3 and 5.

Known cases of HS used or cited here: Sun's coset union bound (Sun 2004), all groups of order below 1440 (Margolis–Schnabel), simple and symmetric groups (Garonzi–Margolis), and solvable groups (Menon, unrefereed preprint).

## 1. Results

A *coset partition* of a finite group G is a partition G = g₁H₁ ⊔ … ⊔ g_kH_k into left cosets of subgroups. G is *HS* if every coset partition with k ≥ 2 has two parts of the same index [G : H_i].

**Condition (\*) on a group F.** Every proper subgroup Y < F has [F : Y] = 5, or [F : Y] divisible by 6, 10 or 15.

**Theorem 6 (Lean: `K235.k235`).** Let G be a finite group and F ⊴ G with G/F solvable. Suppose that F satisfies (\*) and that |G| has no prime factor other than 2, 3, 5. Then every part of every coset partition of G with pairwise distinct indices contains F.

**Corollaries.** Let F ⊴ G with G/F solvable and r = [G : F]. Suppose that F satisfies (\*) and |G| is {2,3,5}-smooth. Examples of such F are A5, SL(2,5), A6, SL(2,9), 3.A6 and PerfectGroup(1920,4). Then:

- (i) if G is not solvable, no coset partition of G with trivial common core ⋂ core(H_i) has pairwise distinct indices. This is unconditional (Lean: `K235.k235_subcase`);
- (ii) G is HS if r < 1440 (Margolis–Schnabel);
- (iii) G is HS for every r if Menon's solvable theorem holds (Lean-checked by its author, unrefereed).

Hence every group of {2,3,5}-smooth order whose solvable residual is A5, SL(2,5), A6, SL(2,9), 3.A6 or PerfectGroup(1920,4) is HS. This is unconditional when [G : F] < 1440 (Margolis–Schnabel). Otherwise it rests on Menon's solvable theorem (arXiv 2611.11002, unrefereed).

*Proof of the corollaries.* (i) By Theorem 6, F ≤ H_i for every i. F is normal, so F ≤ core(H_i) for every i, and F ≤ ⋂ core(H_i) = 1. But F ≠ 1: G/F is solvable and G is not. (ii), (iii) Suppose a coset partition with k ≥ 2 has distinct indices. By Theorem 6 every H_i contains F. Then the images g_iH_i/F, which are cosets of H_i/F, partition G/F, and their indices [G/F : H_i/F] = [G : H_i] are distinct. G/F is solvable of order r. If r < 1440, this contradicts Margolis–Schnabel Theorem A. For every r, it contradicts Menon's Theorem 1.2. The groups in the last sentence are perfect, so G is not solvable and G/F is solvable. Condition (\*) for them is the GAP computation in §7. □

**Mixed quotients.** [MIXED.md](MIXED.md) extends this to quotients that mix 2, 3, 5 with primes ≥ 7 (Theorems 9′, 10, 11; Lean: `lean/MixedFull.lean`).

**Theorem 9 (paper proof only, not in Lean).** In §6. It needs no (\*), and it allows primes ≥ 7 in [G : F].

## 2. Setting and definitions

Fix a finite group G, a normal subgroup F with Q = G/F solvable, and r = |Q|. Fix a coset partition G = g₁H₁ ⊔ … ⊔ g_kH_k with **pairwise distinct** indices d_i = [G : H_i]. Let P be a finite set of primes that contains every prime divisor of |G|. The notation follows Menon (arXiv 2611.11002, Definition 3.1).

- **Quotient and local index.** h_i = [G : H_iF] and l_i = [F : H_i ∩ F]. Then d_i = h_i·l_i.
- **Universal parts.** Part i is *universal* if l_i = 1, that is, F ≤ H_i. Let J = {i : l_i > 1} be the set of non-universal parts.
- **Fibres.** The *fibres* are the F-cosets yF, that is, the points of Q. X_i ⊆ Q is the image of g_iH_i. It is a coset of H_iF/F, so |X_i| = r/h_i. Let T = ⋃_{i∈J} X_i be the set of fibres that some non-universal part meets.
- **ν.** ν = Σ_{i∈J} 1/d_i.
- **Exponent vectors and weights.** For n with prime factors in P, v(n) ∈ ℕ^P is its vector of exponents, and e_p = v(p). Order ℕ^P coordinatewise. For a ∈ ℕ^P, put w(a) = ∏_p p^(−a_p), so w(v(n)) = 1/n. For E ⊆ ℕ^P, put W(E) = Σ_{a∈E} w(a), and Π = Π_P = ∏_{p∈P} p/(p−1) = W(ℕ^P). E + b denotes {a + b : a ∈ E}, and W(E + b) = w(b)·W(E).
- **Up-sets.** ↑S is the up-closure of S ⊆ ℕ^P. E is *up-closed* if E = ↑E. If E is up-closed, then E + b ⊆ E.
- **Classes of local index.** Under (\*), every l_i > 1 is in exactly one of these classes:
  - class A: l_i = 5;
  - class B: 6 | l_i and 5 ∤ l_i;
  - class C: 10 | l_i or 15 | l_i.

  An index divisible by 6 and by 5 is divisible by 30, so it is in class C. Let J_A, J_B ⊆ J be the parts of class A and class B. Let Ω_A = ⋃_{i∈J_A} X_i and Ω_B = ⋃_{i∈J_B} X_i.
- **The parts U, A, B and the shell K.** Define the up-sets
  - U = ↑{v(h_i) : i ∈ J};
  - A = ↑{v(h_i) : i ∈ J_A};
  - B = ↑{v(h_i) : i ∈ J_B}.

  A and B are subsets of U. The *shell* of U, A and B is
  K = (A + v(5)) ∪ (B + v(6)) ∪ (U + v(10)) ∪ (U + v(15)).

### Facts used

- **F1 (coprime subgroups; Sun Lemma 2.1, Korec–Znám, Menon Lemma 2.1).** Let Y and Z be subgroups of a finite group X with coprime indices. Then YZ = X, so every left coset of Y meets every left coset of Z.
  *Proof.* [X : Y∩Z] is divisible by [X : Y] and by [X : Z], so it is divisible by their product. Hence |YZ| = |Y||Z|/|Y∩Z| = |X|·[X : Y∩Z]/([X : Y][X : Z]) ≥ |X|. The cosets aY and bZ meet if and only if a⁻¹b ∈ YZ.
- **F2 (fibre pieces; Menon §3).** Suppose part i meets the fibre yF in a point y′. Then g_iH_i = y′H_i, and g_iH_i ∩ yF = y′H_i ∩ y′F = y′(H_i ∩ F). So the parts that meet yF cut it into left translates of the subgroups H_i ∩ F. Multiply on the left by y⁻¹. The result is a partition of F into left cosets of the H_i ∩ F, with [F : H_i ∩ F] = l_i.
- **F3 (Sun's bound in the quotient; Sun 2004 Theorem 3.1 with H = 1; Menon Theorem 2.4, Lemma 2.5 and Lemma 3.2).**
  - *Sun.* Let L be a finite solvable group and let x_jL_j be finitely many cosets in L. Then |L|·dens(⋃_j [L : L_j]ℤ) ≤ |⋃_j x_jL_j|. The cosets need not cover L.
  - *Lemma 2.5.* For positive integers h_j with prime factors in P, W(↑{v(h_j)}) = Π_P·dens(⋃_j h_jℤ).
  - *Combined.* Apply Sun in Q to the cosets X_i, which have indices h_i. For every I ⊆ J, and every P that contains the primes of the h_i:

    W(↑{v(h_i) : i ∈ I}) ≤ (Π_P / r)·|⋃_{i∈I} X_i|.
  - *|T| = rν.* A universal part contains every fibre it meets. So no fibre in T meets a universal part, and the union of the non-universal parts is the full preimage of T. That union has |G|·ν elements, so |T| = rν. In particular W(U) ≤ Π·ν.

  Only G/F needs to be solvable here, not G.
- **F4 (Menon Theorem 1.2).** Every solvable group is HS. Only corollary (iii) uses it.

## 3. Weight lemmas

**Lemma 1 (two-direction peel; Lean: `K235.peel23`, from `ShellCore.W_iUnion_shift_add`).** Let U ⊆ ℕ^P be up-closed and p ≠ q in P. Then
W((U + e_p) ∪ (U + e_q)) ≤ (1 − (1 − 1/p)(1 − 1/q))·W(U).
For p = 2, q = 3 the constant is 2/3.

*Proof.* U is up-closed, so U + e_p ⊆ U and U + e_q ⊆ U. Put V₁ = U ∖ (U + e_p). Then W(V₁) = (1 − 1/p)·W(U).

*Claim:* V₁ ∩ (U + e_q) ⊆ V₁ + e_q. Take x ∈ V₁ with x = y + e_q and y ∈ U. Suppose y ∈ U + e_p, say y = z + e_p with z ∈ U. Then x = (z + e_q) + e_p ∈ U + e_p, which contradicts x ∈ V₁. So y ∈ V₁.

Hence W(V₁ ∩ (U + e_q)) ≤ W(V₁)/q. So W(U ∖ ((U + e_p) ∪ (U + e_q))) ≥ (1 − 1/q)·W(V₁) = (1 − 1/p)(1 − 1/q)·W(U). Subtract this from W(U). □

**Lemma 2 (shift difference; Lean: `K235.W_sh_diff`).** Let E ⊆ ℕ^P be up-closed with W(E) < ∞, and let a, b ∈ ℕ^P. Then E + a + b ⊆ E + a, and
W((E + a) ∖ (E + a + b)) = w(a)·(1 − w(b))·W(E).

*Proof.* E + b ⊆ E, so E + a + b ⊆ E + a. The two weights are w(a)W(E) and w(a)w(b)W(E). □

**Lemma 3 (combined shell bound; Lean: `K235.shellK`).** Let 2, 3, 5 ∈ P. Let U ⊆ ℕ^P be up-closed, and let A, B ⊆ U be up-closed. Then the shell K = (A + v(5)) ∪ (B + v(6)) ∪ (U + v(10)) ∪ (U + v(15)) satisfies

W(K) ≤ (2/15)·W(U) + (1/10)·W(A) + (2/15)·W(B).

*Proof.* Put C = (U + v(10)) ∪ (U + v(15)). Then K = C ∪ ((A + v(5)) ∖ C) ∪ ((B + v(6)) ∖ C). Bound each piece:

1. C = ((U + e₂) ∪ (U + e₃)) + e₅. By Lemma 1, W(C) ≤ (1/5)(2/3)·W(U) = (2/15)·W(U).
2. A ⊆ U, so A + v(5) + e₂ = A + v(10) ⊆ C. Hence (A + v(5)) ∖ C ⊆ (A + v(5)) ∖ (A + v(5) + e₂). By Lemma 2, this set has weight (1/5)(1/2)·W(A) = W(A)/10.
3. B is up-closed and B ⊆ U, so B + v(6) + e₅ = (B + e₃) + v(10) ⊆ B + v(10) ⊆ C. Hence (B + v(6)) ∖ C ⊆ (B + v(6)) ∖ (B + v(6) + e₅). By Lemma 2, this set has weight (1/6)(4/5)·W(B) = (2/15)·W(B). □

**Lemma 3′ (the {6, 10, 15} shell; the case A = ∅).** For up-closed U ⊆ ℕ^P with 2, 3, 5 ∈ P,
W((U + v(6)) ∪ (U + v(10)) ∪ (U + v(15))) ≤ (4/15)·W(U),
with equality for U = ℕ^P.

*Proof.* Apply Lemma 3 with A = ∅ and B = U. For U = ℕ^P, the left side is Π·dens(6ℤ ∪ 10ℤ ∪ 15ℤ) by Lemma 2.5. By inclusion–exclusion the density is (5 + 3 + 2 − 3 + 1)/30 = 8/30. So the left side is (8/30)·W(ℕ^P) = (4/15)·W(ℕ^P). □

### The sharp 4/15 bound

Lemma 3′ is sharp: no constant below 4/15 holds for the three shifts 6, 10, 15, because U = ℕ^P attains it. The generic product-chain bound for three shifts treats them as independent. Its constant is 1 − (5/6)(9/10)(14/15) = 0.3, and 0.3·Π_{2,3,5} = 9/8 > 1, which is too weak for Theorem 6. Lemma 3 gains by using that 6, 10 and 15 share prime factors.

At P = {2,3,5}, (4/15)·Π = (4/15)(15/4) = 1 exactly, so the final chain in Theorem 6 has no slack. A prime p ≥ 7 dividing |G| multiplies Π by p/(p − 1). Then the same chain gives a bound above ν, and the argument fails.

## 4. Fibre separation

**Lemma 5 (fibre separation; Lean: `K235.fibre_separation`).** Assume (\*). Then Ω_A and Ω_B are disjoint subsets of T, so |Ω_A| + |Ω_B| ≤ |T| = rν.

*Proof.* Both sets lie in T by definition. Suppose a part i ∈ J_A and a part j ∈ J_B meet the same fibre yF. By F2, after left multiplication by y⁻¹, they give two disjoint left cosets in F, one of H_i ∩ F (index 5) and one of H_j ∩ F (index l_j with 5 ∤ l_j). These indices are coprime. So by F1 the two cosets meet, which is a contradiction. (This is the first assertion of Menon's Lemma 6.1.) □

Lemma 5 uses only the classes of the local indices. It does not use distinct indices. The Lean statement is slightly more general: it holds for any part of local index 5 and any part of local index prime to 5.

## 5. Proof of Theorem 6

Take P = {2, 3, 5}, so Π = 2·(3/2)·(5/4) = 15/4. Every d_i, h_i and l_i divides |G|, so it is {2,3,5}-smooth and has an exponent vector in ℕ^P. Suppose J ≠ ∅, and define U, A, B and K as in §2. U is nonempty.

1. **The index vectors lie in the shell.** Let V = {v(d_i) : i ∈ J}. For i ∈ J, v(d_i) = v(h_i) + v(l_i), and v(h_i) ∈ U. By (\*), l_i falls in one class:
   - **class A:** l_i = 5, so v(d_i) ∈ A + v(5);
   - **class B:** 6 | l_i. Here l_i is {2,3,5}-smooth, so v(l_i) − v(6) ∈ ℕ^P. B is up-closed, so v(d_i) ∈ B + v(6);
   - **class C:** 10 | l_i or 15 | l_i. U is up-closed, so v(d_i) ∈ (U + v(10)) ∪ (U + v(15)).

   Hence V ⊆ K.
2. **The strict step.** The d_i are pairwise distinct, so i ↦ v(d_i) is injective on J and W(V) = Σ_{i∈J} 1/d_i = ν. V is finite. K contains U + v(10), which is infinite because U is nonempty. So K contains a point x ∉ V, and ν + w(x) ≤ W(K) with w(x) > 0. (The Lean proof takes x = v(h_{i₀}) + v(10) + M·e₂ for M larger than every 2-exponent in V.) Also W(K) ≤ Π < ∞. So ν < W(K).
3. **Weight bound.** By Lemma 3, W(K) ≤ (2/15)·W(U) + (1/10)·W(A) + (2/15)·W(B) ≤ (2/15)·(W(U) + W(A) + W(B)).
4. **Sun's bound.** By F3, W(U) ≤ Πν, W(A) ≤ (Π/r)·|Ω_A| and W(B) ≤ (Π/r)·|Ω_B|. By Lemma 5, W(A) + W(B) ≤ (Π/r)·|T| = Πν.
5. **Contradiction.** ν < W(K) ≤ (2/15)·2Πν = (4/15)(15/4)·ν = ν.

So J = ∅: every part contains F. □

For A6 (and SL(2,9), 3.A6), class A is empty. Then A = ∅, Lemma 5 is not needed, and Lemma 3′ gives ν < (4/15)·Πν = ν directly.

### Where distinctness is used

Distinctness is used only in step 2, to get W(V) = ν. Lemma 1, Lemma 3, Lemma 5 and Sun's bound all hold for any coset partition. Without distinctness, the chain W(K) ≤ (4/15)Πν = ν still holds, and it can be attained. Take the cosets of one subgroup H with HF = G and [F : H ∩ F] = 6. Then U = B = ℕ^P, A = ∅, and W(K) = 1 = ν, while V = {v(6)} has weight 1/6. So the strict inequality ν < W(K) is exactly what distinct indices provide, and the proof has no other slack.

## 6. Theorem 9: quotients with a prime ≥ 7 (paper proof only)

This section is **not formalised in Lean**. The proof below was checked by the referee (§8).

For F, let s(F) be the maximum of Σ_{λ∈S} 1/λ over the sets S of proper subgroup indices of F that are pairwise non-coprime. For r, let Π_r = ∏_{p | r} p/(p − 1), with Π_1 = 1.

**Theorem 9.** Let F ⊴ G with G/F solvable and r = [G : F]. If s(F)·Π_r < 1, then every part of every coset partition of G with pairwise distinct indices contains F.

*Proof.* Let P_r be the set of primes dividing r. Every h_i divides r. For each value λ of a local index, let J_λ = {i ∈ J : l_i = λ}. The d_i = h_i·λ are distinct, so the h_i with i ∈ J_λ are distinct. Put U^λ = ↑{v(h_i) : i ∈ J_λ} ⊆ ℕ^{P_r} and Ω_λ = ⋃_{i∈J_λ} X_i. F3 holds with P = P_r, because Lemma 2.5 and Sun need only the primes of the h_i. Hence

Σ_{i∈J_λ} 1/h_i ≤ W(U^λ) ≤ (Π_r/r)·|Ω_λ|.

Sum over λ:

ν = Σ_λ (1/λ) Σ_{i∈J_λ} 1/h_i ≤ (Π_r/r) Σ_λ |Ω_λ|/λ = (Π_r/r) Σ_{y∈T} Σ_{λ∈σ(y)} 1/λ.

Here σ(y) is the set of local indices of the non-universal parts that meet the fibre y. By F2 and F1, the elements of σ(y) are pairwise non-coprime, so the inner sum is at most s(F). Hence ν ≤ Π_r·s(F)·|T|/r = Π_r·s(F)·ν. Since Π_r·s(F) < 1, ν = 0 and J = ∅. □

The values of s(F), by exact computation over all subsets, and the resulting thresholds are:

| F | s(F) | Theorem 9 applies when Π_r < |
|---|---|---|
| A5 | 31/60 | 60/31 ≈ 1.935 |
| SL(2,5) | 71/120 | 120/71 ≈ 1.690 |
| A6 | 11/20 | 20/11 ≈ 1.818 |
| SL(2,9) | 23/40 | 40/23 ≈ 1.739 |
| 3.A6 | 19/30 | 30/19 ≈ 1.579 |
| PerfectGroup(1920,4) | 1231/1920 | 1920/1231 ≈ 1.560 |

For A5, SL(2,5) and A6, this covers the following quotients:

- r = p^a with p ≥ 3 prime (Π_r ≤ 3/2);
- r whose prime factors are all ≥ 7, with at most seven of them (Π for 7, 11, …, 29 is ≈ 1.6883 < 120/71);
- for A5 also r = 15 and r = 45 (Π_r = 15/8).

For these six groups s(F) > 1/2, so Theorem 9 never applies to even r > 1, because then Π_r ≥ 2. The smallest quotient that neither theorem covers is r = 14, for A5, SL(2,5) and A6.

## 7. Condition (\*) for specific groups (GAP)

GAP computed the indices of all conjugacy classes of subgroups, including the trivial subgroup. Class A is {5}. Class B is the indices divisible by 6 and not by 5. Every other index is divisible by 10 or 15.

| F | Proper subgroup indices | Class B |
|---|---|---|
| A5 | 5, 6, 10, 12, 15, 20, 30, 60 | 6, 12 |
| SL(2,5) | 5, 6, 10, 12, 15, 20, 24, 30, 40, 60, 120 | 6, 12, 24 |
| A6 | 6, 10, 15, 20, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360 | 6, 36, 72 |
| SL(2,9) | 6, 10, 15, 20, 30, 36, 40, 45, 60, 72, 80, 90, 120, 144, 180, 240, 360, 720 | 6, 36, 72, 144 |
| 3.A6 = PerfectGroup(1080,1) | 6, 10, 15, 18, 20, 30, 36, 40, 45, 60, 72, 90, 108, 120, 135, 180, 216, 270, 360, 540, 1080 | 6, 18, 36, 72, 108, 216 |
| PerfectGroup(1920,4) = 2⁵.A5 | 5, 6, 10, 12, 15, 20, 24, 30, 40, 60, 80, 96, 120, 160, 192, 240, 320, 384, 480, 640, 960, 1920 | 6, 12, 24, 96, 192, 384 |

PerfectGroup(1920,4) is an identifier in the GAP perfect-groups library. The other six perfect groups of order 1920 fail (\*): they have index 16, and some also have index 32. A5 × A5 and SL(2,5) × A5 fail (\*): the subgroup A4 × A4, or its preimage, has index 25.

## 8. Tests

The independent referee ran these tests. The counts are as the referee reported them.

- **Weight lemmas.** 4000 random head sets in ℕ^{2,3,5} and ℕ^{2,3,5,7}, with exact rational densities: 0 failures for Lemmas 1 and 3. The maximum ratio is 1, so the lemmas are tight. Equality in Lemma 3′ at U = ℕ^P was confirmed: dens(6ℤ ∪ 10ℤ ∪ 15ℤ) = 8/30.
- **Sun's bound, unbiased.** 42000 random coset families in 14 solvable groups: 0 failures. A5 and S5 also showed 0 failures, so this probe has little power.
- **Sun's bound, adversarial.** 96000 families with small subgroups and forced overlaps in 16 solvable groups: 0 failures. The A5 control gives 5 failures (ratio 9/10), which shows that the probe can detect a failure.
- **Random coset partitions.** About 5000 partitions from the referee's own generator (intersections with conjugates, maximal subgroups and cyclic subgroups). Groups: S5; A5 × C2, C3, C4, C5, S3, C2², D10; SL(2,5) × C2, C3, C5; both groups 2.S5; S6, PGL(2,9), M10, Aut(A6), A6 × C2; A5 × C7, C14, C7⋊C3; SL(2,5) × C7. Checked: the classes, |T| = rν, Lemma 5, non-coprime fibres, Sun's bound for J, J_A, J_B and each J_λ, the Theorem 9 fibre sum, V ⊆ K, Lemma 3, and dens(K) ≤ (4/15)ν end to end. Result: 0 failures. Only 8 partitions have both class-A and class-B parts, so Lemma 5 rests on its proof, not on this test.
- **Condition (\*).** All subgroup classes of SL(2,9), 3.A6 and PerfectGroup(1920,4): no index fails.

**Caveat.** Margolis–Schnabel show that every group of order below 1440 is HS. So Theorem 6 is vacuous on every group small enough to test. The tests check the inequalities in the proof, not the conclusion.

The author also ran separate tests, which found 0 failures:

- 1000 + 870 random partitions of {2,3,5}-groups, and of A5 × C7, SL(2,5) × C7, A5 × (C7⋊C3) and A6 × C7 for Theorem 9;
- 5880 random up-sets for Lemmas 1 and 3.

## 9. Trust base

Here "refereed" means checked line by line by a non-author referee inside this project, with independent tests. It is not journal peer review.

- **Theorem 6 and corollary (i).** The paper proof was refereed by a non-author, who passed every step. The Lean check (§10) is separate from the referee's review: the referee did not run Lean. The Lean file proves Sun's bound itself (Menon's formalisation of Sun's Theorem 3.1 with H = 1, in a solvable group). So the Lean result depends only on the Lean kernel, Mathlib and the three standard axioms, and on the Lean statement matching the paper (§10).
- **Condition (\*) for named groups.** GAP computations (§7), not in Lean. The name PerfectGroup(1920,4) depends on the numbering in the GAP library.
- **Corollaries (ii) and (iii).** Margolis–Schnabel Theorem A (published) for r < 1440. Menon's Theorem 1.2 for r ≥ 1440: a preprint, not refereed, which its author states is formalised in Lean. The Lean file here includes part of Menon's library, but not his main theorem.
- **Theorem 9.** Paper proof, refereed, not in Lean. Its s(F) values are GAP computations.
- **Lemma 3′, the sharp 4/15 bound and the table in §7.** Paper and GAP only.

## 10. Lean

The file is `lean/K235Full.lean`, 4,056 lines and self-contained, with no `sorry`. It contains Menon's Apache-2.0 library (credited in the header and in `lean/NOTICE`), three adapted lemmas and new code.

### Statement match

`K235.k235` has these hypotheses:

- `hQ : IsSolvable (G ⧸ F)`;
- `hF : ∀ H : Subgroup G, ¬ F ≤ H → ClassOK (H.relIndex F)`, where `ClassOK n` means n = 5 ∨ 6 ∣ n ∨ 10 ∣ n ∨ 15 ∣ n, and `H.relIndex F` = [F : H ∩ F];
- `h235 : (Nat.card G).primeFactors ⊆ {2, 3, 5}`;
- `hdist`: the parts have pairwise distinct indices.

The conclusion is `∀ i, F ≤ P.parts i`. Here P is an `Erdos274.Group.ExactCovering`, which matches the formal-conjectures definition field for field.

`hF` is equivalent to (\*). If F satisfies (\*) and F ⊄ H, then H ∩ F is a proper subgroup of F. Conversely, if Y < F, then Y is a subgroup of G with F ⊄ Y and Y ∩ F = Y.

`G : Type` is in universe 0, which does not restrict the result for finite groups.

### Paper to Lean

| Paper | Lean name |
|---|---|
| Lemma 1 (two-direction peel, p = 2, q = 3) | `K235.peel23` |
| Lemma 1, general form (product chain bound for any finite set of shifts) | `ShellCore.W_iUnion_shift_add`, `ShellCore.prod_mul_le_W_sdiff` |
| Lemma 2 (shift difference) | `K235.W_sh_diff` |
| Lemma 3 (combined shell bound) | `K235.shellK` |
| Lemma 3′ and the 4/15 sharpness | not formalised |
| Lemma 5 (fibre separation) | `K235.fibre_separation` |
| F3, Sun's bound in Q (Menon's Lemma O with G/F solvable) | `ShellCore.sun_bound`, `ShellCore.W_up_heads_family_le'`, `ShellCore.W_up_heads_nonUniv_le'` |
| Sun's Theorem 3.1 with H = 1 for solvable groups (Menon) | `Erdos274.mass_le_ncard_iUnion_orbit` |
| Lemma 2.5 (weight of an up-set equals Π times density; Menon) | `Erdos274.DivisorWeight.W_up_heads`, `Erdos274.DivisorWeight.W_up_heads_le` |
| Π = 15/4 | `K235.PiN_q` |
| X_i equals Menon's shadow | `K235.shadow_eq_img` |
| Theorem 6, steps 1–5 | `K235.k235` |
| Corollary (i) | `K235.k235_subcase` |
| Corollaries (ii), (iii), Theorem 9, §7 | not formalised |

### Build and axioms

The pinned versions are Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and the host project google-deepmind/formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From the root of that checkout:

```sh
lake env lean /path/to/K235Full.lean
```

Output: 0 errors and four deprecation warnings (see `lean/README.md`), then:

```
'K235.k235' depends on axioms: [propext, Classical.choice, Quot.sound]
'K235.k235_subcase' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## References

- M. Herzog and J. Schönheim, Research problem no. 9, Canad. Math. Bull. 17 (1974), 150.
- I. Korec and Š. Znám, On disjoint covering of groups by their cosets, Math. Slovaca 27 (1977), 3–7.
- Z.-W. Sun, On the Herzog–Schönheim conjecture for uniform covers of groups, J. Algebra 273 (2004), 153–175. [arXiv:math/0306099](https://arxiv.org/abs/math/0306099)
- L. Margolis and O. Schnabel, The Herzog–Schönheim conjecture for small groups and harmonic subgroups, Beitr. Algebra Geom. 60 (2019), 399–418. [arXiv:1803.03569](https://arxiv.org/abs/1803.03569)
- M. Garonzi and L. Margolis, The Herzog–Schönheim conjecture for simple and symmetric groups, Algebra & Number Theory, to appear. [arXiv:2509.25118](https://arxiv.org/abs/2509.25118)
- M. Menon, The Herzog–Schönheim conjecture for solvable groups, preprint (unrefereed), arXiv:2611.11002v1, 7 Nov 2026. [arXiv:2611.11002](https://arxiv.org/abs/2611.11002). Lean source: github.com/Jostamon/erdos274-hs-solvable, commit d701decf37c225a3e5326fade4bd92121b1f93d4.
- Erdős Problem #274, erdosproblems.com/274. The formal statement is in google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/274.lean`.
