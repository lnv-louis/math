# Herzog–Schönheim: quotients that mix 2, 3, 5 with a prime ≥ 7

Status: **r = 14, 21, 28, 42 are settled for F = A5, and also for SL(2,5) and A6.** Three new results:

- Theorem 9′ improves Theorem 9 by replacing Π_r with σ(r)/r.
- Theorem 10 is a finite criterion for any r. It needs no smoothness of |G|.
- Theorem 11 is a product theorem for r = r₀·m, where r₀ is {2,3,5}-smooth and gcd(m, 30) = 1. Its condition is c_S(F)·σ(m)/m < 1, with c_S(F) < 1 computed exactly for every S ⊊ {2,3,5}.

Open: every r = r₀·m with FB(F, r₀)·σ(m)/m ≥ 1 (§6). This set is infinite for every S, because σ(m)/m is unbounded. For A5 and r ≤ 3000, only 1260, 1680, 2520 and 2772 remain open here; [SLICE.md](SLICE.md) settles 1260, 1680, 2772 (and 3024), leaving 2520.

Lean: `lean/MixedFull.lean` proves Lemma H, Corollary H1, Lemma S (count form), Theorems 9′, 10 and 11, and the A5 instances r = 14, 21, 28, 42, with no `sorry`. Lemma 12 and the LP certificates for r₀ > 6 are not formalized.

Notation as in [SHELL.md](SHELL.md) §2. G is finite, F ⊴ G, Q = G/F is solvable, and r = |Q|. A coset partition G = ⊔ g_iH_i has pairwise distinct indices d_i = h_i·l_i, where h_i = [G : H_iF] and l_i = [F : H_i ∩ F]. J = {i : l_i > 1}. X_i ⊆ Q is the image of part i, with |X_i| = r/h_i. T = ⋃_{i∈J} X_i, and ν = Σ_{i∈J} 1/d_i = |T|/r (F3 in SHELL.md).

## 0. Objects on the divisor lattice

Div(r) is the set of divisors of r, ordered by divisibility. Every h_i divides r.

- An **up-set** D ⊆ Div(r) satisfies: g ∈ D, g | g′ | r ⇒ g′ ∈ D. For heads H, ↑_r H = {g | r : h | g for some h ∈ H}.
- **Count measure.** π_r(D) = Σ_{g∈D} φ(r/g)/r. For an up-set D, π_r(D) is the density of ⋃_{g∈D} gℤ, because #{0 ≤ n < r : gcd(n, r) = g} = φ(r/g), and h | n ⟺ h | gcd(n, r) when h | r. Also π_r(Div(r)) = 1.
- **Weight.** W(S) = Σ_{d∈S} 1/d for a finite S ⊆ ℕ. For L, X ⊆ ℕ, L·X = {lx : l ∈ L, x ∈ X}.

**Lemma S (Sun, count form).** For any family I of parts, r·π_r(↑_r{h_i : i ∈ I}) ≤ |⋃_{i∈I} X_i|.

*Proof.* Apply Sun's Theorem 3.1 with H = 1 in the solvable group Q to the cosets X_i, which have indices h_i:
|⋃ X_i| ≥ #{0 ≤ n < r : h_i | n for some i} = r·π_r(↑_r{h_i}). (Lean: `ShellCore.sun_bound` is the divisor-mass form, and `Mixed.sun_count` is this count form. The mass of the divisor closure of {r/h_i} equals Σ_{g∈↑{h_i}} φ(r/g).) □

**Lemma H (Harris on Div(m)).** Let m ≥ 1, let ρ(b) = φ(m/b)/m for b | m, and let f: Div(m) → ℝ_{≥0} be increasing (b | b′ ⇒ f(b) ≤ f(b′)). Then

Σ_{b|m} f(b)/b ≤ (σ(m)/m)·Σ_{b|m} ρ(b) f(b).

*Proof.*
1. **Setup.** ρ is a product probability measure: ρ(b) = ∏_{p^a ∥ m} ρ_p(v_p(b)) with ρ_p(e) = φ(p^{a−e})/p^a, and Σ_e ρ_p(e) = 1. Write 1/b = ρ(b)·k(b), where k(b) = (m/b)/φ(m/b) = ∏_{p | m/b} p/(p−1) = ∏_p k_p(v_p(b)), and k_p(e) = p/(p−1) for e < a, k_p(a) = 1. Each k_p is positive and decreasing. So the claim is E_ρ[fk] ≤ E_ρ[f]·E_ρ[k], and E_ρ[k] = Σ_b 1/b = σ(m)/m.
2. **One prime (Chebyshev's sum inequality).** On a chain with a probability measure, let f be increasing and k decreasing. Then Σ_{x,y} ρ(x)ρ(y)(f(x) − f(y))(k(x) − k(y)) ≤ 0, which is E[fk] ≤ E[f]E[k].
3. **Induction on the number of primes.** Write Div(m) = Div(p^a) × Div(m′) and ρ = ρ_p ⊗ ρ′. For a fixed x, f(x, ·) is increasing and k = k_p(x)·k′ with k′ decreasing. By induction, E′[f(x,·)k′] ≤ E′[f(x,·)]·E′[k′].
4. **Combine.** Multiply by k_p(x) ≥ 0 and average over x. Then E[fk] ≤ E′[k′]·E_p[k_p·Φ], where Φ(x) = E′[f(x,·)] is increasing in x. By step 2, this is at most E′[k′]·E_p[k_p]·E_p[Φ] = E[k]·E[f]. □

**Corollary H1.** For an up-set D ⊆ Div(r), W(D) ≤ (σ(r)/r)·π_r(D). (Take f = 1_D.)

## 1. Theorem 9′ (truncated index-sum criterion)

**Theorem 9′.** If s(F)·σ(r)/r < 1, every part of a distinct-index coset partition of G contains F.

*Proof.*
1. **Per local index.** For each λ, let J_λ = {i ∈ J : l_i = λ} and D_λ = ↑_r{h_i : i ∈ J_λ}. The h_i with i ∈ J_λ are distinct (distinct d_i) and lie in D_λ. So by Corollary H1 and Lemma S, Σ_{i∈J_λ} 1/h_i ≤ W(D_λ) ≤ (σ(r)/r)π_r(D_λ) ≤ (σ(r)/r)|Ω_λ|/r.
2. **Sum over λ.** Continue exactly as in Theorem 9: ν ≤ (σ(r)/r)·s(F)·ν, so ν = 0. □

For r > 1, σ(r)/r < Π_r always holds, so Theorem 9′ is strictly stronger than Theorem 9. Examples:

| F | r | (s(F)) · σ(r)/r | Verdict |
|---|---|---|---|
| A5 | 14 | (31/60)(12/7) = 31/35 | settled (Theorem 9 needed Π = 7/3) |
| A5 | 21 | (31/60)(32/21) = 248/315 | settled (already by Theorem 9: Π_21 = 7/4 < 60/31) |
| A6 | 14 | (11/20)(12/7) = 33/35 | settled |
| SL(2,5) | 21 | (71/120)(32/21) = 284/315 | settled |
| SL(2,5) | 14 | (71/120)(12/7) = 71/70 | fails; settled by Theorem 10 |
| any of the three | 28, 42 | σ/r = 2, 16/7 | fails; settled by Theorem 10 |

## 2. Theorem 10 (finite truncated shell criterion)

**Setting.** Let Λ_A ⊆ {5} and let Λ_B, Λ_C be finite sets of integers with gcd(5, l) = 1 for every l ∈ Λ_B. Suppose every local index l_i > 1 lies in Λ_A ∪ Λ_B ∪ Λ_C. For F with (\*), take Λ_A = {5} ∩ indices, Λ_B = the class-B indices and Λ_C = the class-C indices. For A5: Λ_B = {6, 12} and Λ_C = {10, 15, 20, 30, 60}.

For up-sets A, B, U ⊆ Div(r), define the truncated shell Sh(A, B, U) = Λ_A·A ∪ Λ_B·B ∪ Λ_C·U ⊆ ℕ.

**Crit(F, r).** For all up-sets A, B ⊆ U ⊆ Div(r) with U ≠ ∅:

W(Sh(A, B, U)) < max(π_r(U), π_r(A) + π_r(B)).

**Theorem 10.** In this setting, if Crit(F, r) holds, every part of every coset partition of G with pairwise distinct indices contains F. No condition on the primes of |G| is needed.

*Proof.*
1. **Setup.** Suppose J ≠ ∅. Let J_A = {i ∈ J : l_i ∈ Λ_A} and J_B = {i ∈ J : l_i ∈ Λ_B}. Put U = ↑_r{h_i : i ∈ J}, A = ↑_r{h_i : i ∈ J_A} and B = ↑_r{h_i : i ∈ J_B}. These are up-sets with A, B ⊆ U and U ≠ ∅.
2. **The indices lie in the shell.** For i ∈ J, d_i = l_i·h_i with h_i ∈ U, and h_i ∈ A if l_i ∈ Λ_A, and h_i ∈ B if l_i ∈ Λ_B. So V = {d_i : i ∈ J} ⊆ Sh(A, B, U). The d_i are distinct, so ν = W(V) ≤ W(Sh(A, B, U)).
3. **Sun.** Lemma S on J gives π_r(U) ≤ |T|/r = ν.
4. **Fibre separation.** A fibre met by a part with l = 5 meets no part with l ∈ Λ_B, by F1 and F2 (SHELL.md Lemma 5; Lean `K235.fibre_separation`, which needs only gcd(5, l_j) = 1). So Ω_A ∩ Ω_B = ∅. Lemma S on J_A and on J_B then gives π_r(A) + π_r(B) ≤ (|Ω_A| + |Ω_B|)/r ≤ ν.
5. **Contradiction.** W(Sh) ≥ ν ≥ max(π_r(U), π_r(A) + π_r(B)), which contradicts Crit(F, r). □

Theorem 10 needs no strictness step. The truncated shell is finite, so Crit must hold with a strict inequality.

### Computation (`union.py`, exact rationals, all triples)

The maximum of W(Sh)/max(π_r(U), π_r(A)+π_r(B)) is denoted R(F, r).

| r | R(A5, r) | R(SL(2,5), r) | R(A6, r) |
|---|---|---|---|
| 14 | 71/105 ≈ 0.676 | 151/210 ≈ 0.719 | 79/105 ≈ 0.752 |
| 21 | 46/63 ≈ 0.730 | 263/315 ≈ 0.835 | 76/105 ≈ 0.724 |
| 28 | 151/210 ≈ 0.719 | 311/420 ≈ 0.740 | 57/70 ≈ 0.814 |
| 42 | 263/315 ≈ 0.835 | 559/630 ≈ 0.887 | 268/315 ≈ 0.851 |

All are below 1, so **Theorem 10 settles r = 14, 21, 28, 42 for A5, SL(2,5) and A6.**

In every case the maximum is attained at the full configuration A = ∅ and B = U = Div(r): every non-universal part is of class B or C, and every head h | r occurs. Then R = W((Λ_B ∪ Λ_C)·Div(r)). This is the general mechanism. Sun's bound is tight only when all heads h | r occur for every λ. But the indices d = λh must be distinct, so the λ-families are charged once on their union (λ·Div(r)), not once per λ as in Theorem 9. Truncating to h | r caps that union at a finite set.

Corollary (with Margolis–Schnabel or Menon for G/F, as in SHELL.md corollaries (ii), (iii)). If G^(∞) ∈ {A5, SL(2,5), A6} and [G : G^(∞)] ∈ {14, 21, 28, 42}, then G is HS. Each of these r is below 1440, so Margolis–Schnabel suffices for G/F. Under a trivial common core, F ≤ ⋂ core(H_i) = 1, which is a contradiction, so no HS input is needed there.

## 3. Theorem 11 (product form r = r₀·m)

**Theorem 11.** Assume the setting of §2, and also that every element of Λ_A ∪ Λ_B ∪ Λ_C is {2,3,5}-smooth (true when |F| is). Let r = r₀·m, where r₀ is {2,3,5}-smooth and gcd(m, 30) = 1. Let c_U, c_A, c_B ≥ 0 satisfy the linear shell bound

(LSB) W(Sh(A₀, B₀, U₀)) ≤ c_U π_{r₀}(U₀) + c_A π_{r₀}(A₀) + c_B π_{r₀}(B₀) for all up-sets A₀, B₀ ⊆ U₀ ⊆ Div(r₀).

If (σ(m)/m)·(c_U + max(c_A, c_B)) < 1, every part of every distinct-index coset partition of G contains F.

*Proof.* We show that Crit(F, r) holds, and then apply Theorem 10.

1. **Slices.** Div(r) = Div(r₀) × Div(m) via g = g₀b. For an up-set X ⊆ Div(r) and b | m, put X_b = {g₀ | r₀ : g₀b ∈ X}. It is an up-set of Div(r₀), and b | b′ ⇒ X_b ⊆ X_{b′}.
2. **The shell splits.** Every λ is coprime to m, so λg₀b has m-part exactly b. Hence Sh(A, B, U) = ⊔_{b|m} b·Sh(A_b, B_b, U_b), a disjoint union, and W(Sh(A, B, U)) = Σ_b W(Sh(A_b, B_b, U_b))/b.
3. **π splits.** φ is multiplicative, so π_r(X) = Σ_{b|m} ρ(b)·π_{r₀}(X_b), with ρ(b) = φ(m/b)/m.
4. **Apply LSB and Lemma H.** By LSB in each slice, W(Sh) ≤ Σ_b f(b)/b with f(b) = c_U π_{r₀}(U_b) + c_A π_{r₀}(A_b) + c_B π_{r₀}(B_b). This f is nonnegative and increasing. By Lemma H:
   W(Sh) ≤ (σ(m)/m)·Σ_b ρ(b) f(b) = (σ(m)/m)(c_U π_r(U) + c_A π_r(A) + c_B π_r(B)) ≤ (σ(m)/m)(c_U + max(c_A, c_B))·max(π_r(U), π_r(A) + π_r(B)).
5. **Conclude.** This is strictly less than max(…) because U ≠ ∅ gives π_r(U) > 0. So Crit(F, r) holds. □

Write c(F, r₀) for the least c_U + max(c_A, c_B) over all LSB triples. For one r₀ it is a finite LP (`cS.py`, which outputs an exact certificate (c_U, c_A = c_B)). The next lemma bounds it uniformly over r₀.

**Lemma 12 (limit constants).** Let S ⊆ {2,3,5} with S ≠ {2,3,5}. Let c_U, c_A, c_B be the constants in the table below. Then LSB holds for every r₀ whose prime factors lie in S. Hence c(F, r₀) ≤ c_S(F) := c_U + max(c_A, c_B).

*Proof.*
1. **Lift to ℕ^S.** Take X ⊆ Div(r₀) and its up-closure X̂ = ↑v(X) ⊆ ℕ^S. Then W(Sh(A₀, B₀, U₀)) ≤ W(Λ_A·Â ∪ Λ_B·B̂ ∪ Λ_C·Û), where points are read as integers. Also π_{r₀}(X) = dens(⋃_{h∈X} hℤ) = W_S(X̂)/Π_S (Menon Lemma 2.5; Lean `DivisorWeight.W_up_heads`). So it is enough to bound the ℕ^S-weight.
2. **Slices.** Split each λ ∈ Λ as t·s, with t its non-S part and s its S-part. In the slice t, the shell is ⋃_{s∈Σ_U}(Û + s) ∪ ⋃_{s∈Σ_B}(B̂ + s) ∪ ⋃_{s∈Σ_A}(Â + s).
3. **U-part.** The U-part has weight at most (1 − ∏_{s∈Σ_U}(1 − w(s)))W(Û). This is the product chain bound, for an up-set E and arbitrary shifts s_1, …, s_k (Lean `ShellCore.prod_mul_le_W_sdiff` and `ShellCore.W_iUnion_shift_add`).
   *Proof.* Put V_0 = E and V_j = E ∖ ⋃_{i≤j}(E + s_i). We claim V_j ∩ (E + s_{j+1}) ⊆ V_j + s_{j+1}. Take x = y + s_{j+1} ∈ V_j with y ∈ E. If y ∈ E + s_i for some i ≤ j, then x ∈ E + s_i + s_{j+1} ⊆ E + s_i, because E + s_{j+1} ⊆ E. That contradicts x ∈ V_j. So y ∈ V_j. Hence W(V_{j+1}) ≥ W(V_j) − w(s_{j+1})W(V_j). By induction, W(V_k) ≥ ∏(1 − w(s_i))·W(E), and the union is E ∖ V_k. This is Lemma 1 for k arbitrary shifts.
4. **B-term with shift s.** Let e ≥ 0 be minimal with s + e ≥ σ for some σ ∈ Σ_U. Then B̂ + s + e ⊆ Û + σ, because B̂ ⊆ Û is up-closed. So the part of B̂ + s outside the U-part lies in (B̂ + s) ∖ (B̂ + s + e), which has weight w(s)(1 − w(e))W(B̂) (Lemma 2; `K235.W_sh_diff`). The same holds for A-terms.
5. **Sum.** Add over slices with weight w(t), and convert W = Π_S·π. `peel.py` does this mechanically.
6. **Sharpness.** On Div(r₀), the full configuration (A = ∅ and B = U = Div(r₀), or A = U and B = ∅) has ratio FB(F, r₀), and FB(F, r₀) approaches the bound as the exponents of r₀ grow. So the constants are optimal. The constant c_S is a supremum over r₀; no finite r₀ attains it. `peel.py` prints EXACT. □

Worked example for F = A5 and S = {2,3}. The 5-free slice is B̂ + v(6) (12 is redundant), with weight W(B)/6. The slice with 5-part 5 is 5·(Â ∪ (Û + e₂) ∪ (Û + e₃)), with weight ≤ (1/5)((2/3)W(U) + W(A)/2) by Lemma 1 and Lemma 2. With Π = 3, this gives c_U = 2/5, c_A = 3/10, c_B = 1/2, so c = 9/10. The full configuration A = ∅, B = U = Div(r₀) approaches it as the exponents of r₀ grow.

### Constants c_S(F) and thresholds 1/c_S on σ(m)/m

| S | A5 c_S (1/c) | SL(2,5) c_S (1/c) | A6 c_S (1/c) |
|---|---|---|---|
| ∅ (r₀ = 1) | 31/60 (1.935) | 71/120 (1.690) | 11/20 (1.818) |
| {2} | 2/3 (1.5) | 2/3 (1.5) | 23/30 (1.304) |
| {3} | 7/10 (1.429) | 4/5 (1.25) | 27/40 (1.481) |
| {5} | 7/12 (1.714) | 2/3 (1.5) | 61/96 (1.574) |
| {2,3} | 9/10 (1.111) | 9/10 (1.111) | 9/10 (1.111) |
| {2,5} | 3/4 (1.333) | 3/4 (1.333) | 31/36 (1.161) |
| {3,5} | 25/32 (1.28) | 57/64 (1.123) | 49/64 (1.306) |
| {2,3,5} | 1 (Lemma 3; no room for m > 1) | 1 | 1 |

SL(2,9), 3.A6 and PerfectGroup(1920,4) are in `peel.log`, with the same form.

Consequences for A5. Every part contains F when r = r₀·m (gcd(m, 30) = 1) and:

- r₀ = 2^a: σ(m)/m < 3/2. For example, m = 7·11·13·17·19 (σ(m)/m ≈ 1.497), every m = p^k, and every product of two or three primes ≥ 7.
- r₀ = 3^b: σ(m)/m < 10/7. For example, m = 7·11·13·17.
- r₀ = 5^c: σ(m)/m < 12/7. For example, seven primes ≥ 7.
- r₀ = 2^a 5^c: σ(m)/m < 4/3, e.g. m = 7·11 or 7·13. For r₀ = 3^b 5^c: σ(m)/m < 32/25, e.g. m = 7·11.
- r₀ = 2^a 3^b: σ(m)/m < 10/9. This holds for m = p^k with p ≥ 11, but not for m = 7. For m = 7, r = 2^a 3^b·7 needs a finite r₀ with c(A5, r₀) < 7/8. That fails for a ≥ 4 and b ≥ 3: FB(A5, 432) ≈ 0.8790 ≥ 7/8, and FB is monotone under divisibility of r₀. So every r = 2^a 3^b·7 with a ≥ 4 and b ≥ 3 fails, starting at r = 3024 (`mixed-verify/misc.log`).

Finite r₀ (LP certificates, `cS_*.log` and `cs_big_*.log`, 95 LPs). Examples: c(A5, 6) = 263/360, c(A5, 12) = 559/720, c(A5, 24) = 1151/1440, c(A5, 36) = 1783/2160, c(A5, 72) = 3671/4320, c(A5, 144) = 7447/8640 ≈ 0.862, c(A5, 216) = 11231/12960 ≈ 0.867, c(A5, 30) = 719/900, c(A5, 60) = 509/600, c(A5, 120) = 3143/3600 ≈ 0.873 and c(A5, 300) = 15529/18000 ≈ 0.863. Each is below 7/8, so r = 7r₀ is settled for these r₀. For r₀·7² the condition is c < 49/57 (σ(49)/49 = 57/49), and c ≤ 6/7 suffices for every k ≥ 2 (σ(7^k)/7^k < 7/6). Both hold for r₀ = 6, 12, 24, 36, 72, 30 and 60. Both fail for r₀ = 120, 144, 216 and 300 (`mixed-verify/misc.log`).

The referee (`mixed-verify/conj.py`, `conj_a.log`, `conj_b.log`) certified six more constants exactly: c(A5, 180) = 3241/3600 ≈ 0.900, c(A5, 240) = 85/96 ≈ 0.885, c(A5, 270) = 7001/8100 ≈ 0.864, c(A5, 288) = 14999/17280 ≈ 0.868, c(A5, 324) = 16471/19440 ≈ 0.847 and c(A5, 384) = 18911/23040 ≈ 0.821.

In all 95 LPs and in the referee's 6 certificates, c(F, r₀) = R(F, r₀) = the full-configuration value W((Λ_B ∪ Λ_C)·Div(r₀)) (or the A-variant). Also R(F, r₀m) = c(F, r₀)·σ(m)/m in all checks.

## 4. Relation to Theorems 6 and 9

- Theorem 9 charges each λ separately (a sum over λ instead of a union) and uses Π_r. Theorem 9′ is its truncation.
- For F with (\*), Crit is implied by s(F)σ(r)/r < 1, so Theorem 10 dominates both. Proof: Λ_B ∪ Λ_C and {5} ∪ Λ_C are pairwise non-coprime, so s(F) ≥ s_C + max(1/5, s_B), where s_X = Σ_{λ∈Λ_X} 1/λ. Corollary H1 gives W(Sh) ≤ (σ/r)(π(A)/5 + s_B π(B) + s_C π(U)) ≤ (σ/r)·s(F)·max(π(U), π(A)+π(B)).
- Theorem 11 with m = 1 and S ≠ {2,3,5} gives Theorem 6's conclusion without a strictness step. For S = {2,3,5}, c_S = 1 is attained in the limit (Lemma 3′), so the uniform statement needs Theorem 6's strictness (V finite, K infinite). Each fixed finite r₀ still has c(F, r₀) < 1 when F satisfies (\*).
  *Proof.* After up-closure in ℕ^{2,3,5}, Sh(A, B, U) ⊆ K(Â, B̂, Û), the Lemma 3 shell (Theorem 6 step 1). For U ≠ ∅, Sh is finite and K is infinite, so W(Sh) < W(K) ≤ (1/2)π(U) + (3/8)π(A) + (1/2)π(B) (Lemma 3 with W = (15/4)π). There are finitely many triples, so the maximum c of W(Sh)/((1/2)π(U) + (3/8)π(A) + (1/2)π(B)) is below 1, and (c/2, 3c/8, c/2) is an LSB triple of sum c.
  Hence for every {2,3,5}-smooth r₀ there is ε(F, r₀) > 0 such that r₀·m is settled for every m with σ(m)/m < 1 + ε. For example, c(A5, 60) = 509/600 gives σ(m)/m < 600/509.
- The obstruction is real for this method. The full configuration has ratio FB(F, r₀)·σ(m)/m. So Theorems 10 and 11 cannot settle r₀·m once FB(F, r₀) ≥ m/σ(m). For S = {2,3,5}, FB → 1 as the exponents of 2, 3 and 5 grow, so this happens for every m > 1. For other S it happens once σ(m)/m is large enough, and σ(m)/m is unbounded.

## 5. Tests

- `union.py`, `cS.py` and `peel.py` use exact rationals. An assertion checks that every shell element divides the common denominator. A scaling bug in a first draft truncated 1/d for d > lcm; it was found and fixed before any number above was recorded.
- `mixedtest.g` (log `mixedtest.log`, GAP, seed 274) ran random coset partitions, with repeated indices allowed, on these groups: A5 × C14, S5 × C7 (= A5 ⋊ C14), A5 × D14, A5 × C28, S5 × C14, A5 × C21, A5 × (C7⋊C3), A5 × C42, S5 × C21, SL(2,5) × C14 and A6 × C14. That is 1070 partitions, 100 of them with both A-parts and B-parts.
  - Checks: count-form Sun for J, J_A, J_B and each J_λ; the H1 bound per λ; fibre separation in count and π form; V ⊆ Sh; W(Sh) ≤ R·max(…); W(Sh) ≤ (σ(m)/m)(c_U π(U) + c_A π(A) + c_B π(B)) with the Lemma 12 constants; and W(Sh) < max(…).
  - Result: 0 failures. The largest observed W(Sh)/max(…) equals R(F, r) exactly in every group, so the generator reaches the extremal configuration.
  - Caveat as in SHELL.md: distinct-index partitions do not occur at these orders. The tests check the inequalities, not the conclusion.

## 6. What is open

- **FB(F, r₀)·σ(m)/m ≥ 1 (FAILS).** Here the full configuration has ratio ≥ 1, so Theorems 10 and 11 cannot settle r. This is a failure of the method, not a counterexample. It is not limited to S = {2,3,5}: 2772 = 2²·3²·7·11 has S = {2,3} (FB(A5, 36)·σ(77)/77 ≈ 1.029). The FAILS set is infinite for every S, because σ(m)/m is unbounded. Even with m = 7 and S = {2,3}, every r = 2^a 3^b·7 with a ≥ 4 and b ≥ 3 fails, starting at 3024 (§3). For A5 the smallest failing r is 1260 = 2²·3²·5·7 (FB(A5, 180)·8/7 ≈ 1.029), then 1680, 2520 and 2772 (r ≤ 3000; `status.py`). SL(2,5) starts at 630 and A6 at 420. A new idea is needed here. The multiplicity identity Σ_{i∋y} 1/l_i = 1 on each fibre is not used by Theorems 9–11. Heuristic: a partition that realised the extremal configuration with Q cyclic would need the fibre y = 1 to be met only by parts with h = 1, one per λ. Then Σ 1/l ≤ s(F) < 1 there, which is impossible. So a multiplicity form of Sun's bound is the natural next tool. It was not attempted here.
- **Coverage for r ≤ 3000 with a prime ≥ 7** (`status.py 3000`, 2877 values of r):

  | F | Lemma 12 (T11S) | LP r₀ (T11LP) | CONJ | FAILS |
  |---|---|---|---|---|
  | A5 | 2733 | 140 | 0 | 4 |
  | SL(2,5) | 2714 | 127 | 19 | 17 |
  | A6 | 2711 | 131 | 20 | 15 |

  CONJ means the full-configuration ratio is below 1 but c(F, r₀) has no LP certificate. For A5 the author's run had 8 CONJ r: 1890, 1980, 2016, 2268, 2340, 2640, 2688 and 2970. Their r₀ are 180, 240, 270, 288, 324 and 384, and the referee's six certificates (§3) settle all 8. So A5 is settled for 2873 of the 2877 r ≤ 3000. Only the FAILS 1260, 1680, 2520 and 2772 remain. The SL(2,5) and A6 rows are the author's and were not rechecked. Their CONJ cases are settled if the conjecture c = R holds (it holds in all 101 certificates).
- **Conjecture.** c(F, r₀) = W((Λ_B ∪ Λ_C)·Div(r₀)) (or the A-variant): the full configuration is extremal for every finite r₀.

## References

Full list: [SHELL.md](SHELL.md#references). "Menon x.y" refers to:

- [Menon] M. Menon, The Herzog–Schönheim conjecture for solvable groups, preprint (unrefereed), arXiv:2611.11002v1, 7 Nov 2026. [arXiv:2611.11002](https://arxiv.org/abs/2611.11002). Lean source: github.com/Jostamon/erdos274-hs-solvable.
