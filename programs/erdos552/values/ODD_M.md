# R(C4, K_{1,n}) at n = m² + 2 for odd m

Write f(n) = R(C4, K_{1,n}). Then f(n) > N exactly when some C4-free graph on N vertices has minimum degree at least N − n. At n = m² + 2, Parsons' upper bound gives f(m² + 2) ≤ m² + m + 4.

## Theorem

Let m ≥ 5 be odd, with m ≠ 11 and m + 1 not a perfect square. Then f(m² + 2) ≤ m² + m + 3.

For even m ≥ 4 the same bound holds by parity. This is a special case of Boza's Theorem 5 (arXiv:2409.12770v1); see [STAR_VALUES.md](STAR_VALUES.md), Theorem 1.

- **Not covered:** m = 11 and odd m with m + 1 = s² (m = 15, 35, 63, 99, …). These cases are undecided.
- **Known failure:** at m = 3 (= 2² − 1) the bound really fails, since f(11) = 16 (OEIS A006672).
- **Earlier cases:** [STAR_VALUES.md](STAR_VALUES.md), Theorem 2, is the case m ∈ {7, 9}. It gives f(51) = 59 and f(83) = 93.
- **Next new instances:** m = 13 gives f(171) ≤ 185, and m = 17 gives f(291) ≤ 309. Their lower bounds are open.

## Proof

Let n = m² + 2, N = m² + m + 3 and k = m + 1. Suppose G is C4-free on N vertices with minimum degree at least k. Let A be its adjacency matrix and J the all-ones matrix.

**Step 0 (regular).** A vertex v of degree D has D neighbours u. Each u has at most one neighbour in N(v), so it has at least m − 1 neighbours outside {v} ∪ N(v). These sets are disjoint for different u, because G has no C4. So N ≥ 1 + Dm. If D ≥ k + 1, then N ≥ m² + 2m + 1 > N. So G is k-regular.

**Step 1 (matrix identity).** There are k(k − 1) = m² + m paths v–u–w with w ≠ v. Their endpoints w are distinct, because G has no C4. So exactly two vertices w ≠ v share no neighbour with v. Hence

  A² = mI + J − C,

where C is the adjacency matrix of a 2-regular simple graph, i.e. a disjoint union of cycles. Since C = mI + J − A², the matrix C commutes with A, and C·**1** = 2·**1**.

**Step 2 (spectrum).** A, C and J are commuting symmetric matrices, and A² = mI − C on **1**⊥. So every eigenvalue θ of A on **1**⊥ satisfies θ² = m − μ, where μ is an eigenvalue of C on the same eigenvector.

- **Form of μ.** An L-cycle has eigenvalues 2cos(2πj/L). So μ = 2cos(2πj/d) with gcd(j, d) = 1, for some d dividing a cycle length.
- **Polynomials.** Let P_d be the minimal polynomial of α = 2cos(2π/d). Then θ is a root of Q_d(x) := P_d(m − x²).
- **The eigenvalue k.** It is not such a root, since k² = m² + 2m + 1 > m + 2. So k has multiplicity 1, and tr A = k + (sum of the eigenvalues on **1**⊥).

**Step 3 (irrational μ: φ(d) ≥ 4).** Claim: for odd m ≥ 3, Q_d is irreducible over Q. (The claim fails at m = 1: there d = 5 and 1 − α is a square.)

Let K = Q(α); it has O_K = Z[α]. By Capelli's lemma, Q_d is irreducible iff m − α is not a square in K, and a square root would lie in O_K.

- **(a) 4 | d.** Mod 2, m − α ≡ 1 + α. In characteristic 2 the squares of F₂[x]/(P̄_d) are the classes Σ cᵢ x^{2i}. Write d = 2^a·n₁ with a ≥ 2 and n₁ odd.
  - *n₁ = 1 (so a ≥ 3).* Here α ≡ 0 modulo the prime above 2, which is totally ramified. So P̄_d = x^{2^{a−2}} with 2^{a−2} ≥ 2, and 1 + x is not a sum Σ cᵢ x^{2i}.
  - *n₁ > 1, setup.* Work in L = Q(ζ_d) at a prime 𝔓 above 2. Its ramification index is e = 2^{a−1} ≥ 2, and π = 1 − ε is a uniformizer, where ε is a primitive 2^a-th root of unity. Write ζ = εω with ω a primitive n₁-th root of unity, and W = Z₂[ω] for the unramified ring.
  - *n₁ > 1, squares.* Every integer of the completion is u + πv mod 𝔓² with u, v ∈ W, and the classes of u and v mod 2W are unique. Since 2 ∈ 𝔓², we get (u + πv)² ≡ u² mod 𝔓². So a square has π-digit 0.
  - *n₁ > 1, conclusion.* But m − α ≡ 1 + ζ + ζ⁻¹ ≡ (1 + ω + ω⁻¹) + π(ω⁻¹ − ω) mod 𝔓². Its π-digit ω⁻¹ − ω is nonzero mod 𝔓, because ω̄ has odd order n₁ > 1, so ω̄² ≠ 1.
- **(b) d odd.**
  - *Lift to mod 4.* Here 2 is unramified, so O_K/2 is a product of finite fields of characteristic 2. Square roots mod 2 are therefore unique. Let h = (d + 1)/2 and α_h = ζ^h + ζ^{−h}, so α_h² = α + 2. If γ² = m − α, then γ ≡ 1 + α_h mod 2. Since γ is fixed mod 2, γ² is fixed mod 4: γ² ≡ (1 + α_h)² = 3 + α + 2α_h mod 4. Hence (m − 3)/2 ≡ α + α_h mod 2.
  - *Field equation.* In a residue field, write c ∈ F₂ for (m − 3)/2 mod 2 and b = ā_h, so b² = ā. Then b² + b = c, so b ∈ F₄ and ā ∈ F₄. Now ζ̄ is a root of x² − āx + 1, so ζ̄ ∈ F₁₆. As ζ̄ has order d, d | 15.
  - *d = 15.* ā ∈ F₄ means ζ̄⁴ + ζ̄⁻⁴ = ζ̄ + ζ̄⁻¹, so ζ̄³ = 1 or ζ̄⁵ = 1. That is impossible.
  - *d = 5.* ā is a root of y² + y + 1, so b ∉ F₂, which forces c = 1 and m ≡ 1 (mod 4). Use the norm instead. The norm of m − α is P₅(m) = m² + m − 1, which lies strictly between m² and (m + 1)², so it is not a square.
- **(c) d ≡ 2 (mod 4), d = 2n₁.** Here α = −α′ with α′ = 2cos(2πj′/n₁) in the same field, so m − α = m + α′. The argument of (b) with α′ in place of −α gives (m − 3)/2 ≡ α′_h mod 2. So ā′ ∈ F₂, ζ̄ ∈ F₄ and n₁ | 3, i.e. φ(d) ≤ 2.

So for φ(d) ≥ 4, Q_d is irreducible and even. The characteristic polynomial of A divided by (x − k) has rational coefficients, so all roots of Q_d have the same multiplicity, and these roots sum to 0. They contribute 0 to tr A.

**Step 4 (rational μ ∈ {2, −2, −1, 0, 1}, i.e. d ∈ {1, 2, 3, 4, 6}).**

- **When it matters.** Here Q_d = (m − μ) − x². It contributes 0 to tr A unless m − μ = s² with s ≥ 1. For m ≥ 5, at most one of m − 2, …, m + 2 is a square.
- **Trace.** Let a and b be the multiplicities of s and −s on **1**⊥. Then 0 = tr A = k + s(a − b). So s | k and b − a = k/s.
- **Parity.** By Step 2, a + b is the multiplicity of μ as an eigenvalue of C on **1**⊥. For μ = 1, 0, −1 a cycle contributes 2 when 6, 4 or 3 divides its length, respectively, and 0 otherwise. So a + b is even, and k/s = b − a must be even.

**Step 5 (cases, m odd ≥ 5).**

- No square in m − 2, …, m + 2: tr A = k ≠ 0, a contradiction.
- μ = 2, m = s² + 2: s | s² + 3, so s ∈ {1, 3}, and m = 11. **Not covered.**
- μ = −2, m = s² − 2: s | s² − 1, so s = 1, contradicting m ≥ 5.
- μ = 0, m = s²: s | s² + 1, so s = 1, contradicting m ≥ 5.
- μ = 1, m = s² + 1: s | s² + 2, so s ≤ 2 and m = 5. Then k/s = 3 is odd, a contradiction.
- μ = −1, m = s² − 1 with s even: k/s = s is even. **Not covered.** ∎

The method is that of Parsons (1975, Lemma 4). There n = q² + 1 and C is a perfect matching. Here C is 2-regular, which brings in the cyclotomic fields of Step 3.

## Remark: the case m = 11

Compute tr A³ in two ways.

- **From the spectrum.** The even factors Q_d contribute 0, so tr A³ = k³ + s³(a − b) = k(k² − s²).
- **From Step 1.** A³ = mA + kJ − AC, so tr A³ = kN − tr(AC).
- **Comparing.** tr(AC) = k(2 − μ). At m = 11 (μ = 2) this is 0. So no edge of G joins two C-adjacent vertices, and by Step 1 every edge of G lies in exactly one triangle.

A graph for m = 11 would be 12-regular and C4-free on 135 vertices. We have neither found one nor excluded it.

## Checks

[check_odd_m.py](check_odd_m.py) is pure Python and runs in about 6 s (`python3 -B check_odd_m.py`). It corroborates Steps 3 and 5; it is not part of the proof.

- **Step 3, split primes.** For odd m ≤ 20001 and d ≤ 300 with φ(d) ≥ 4, it certifies that m − α is a non-square modulo a split prime. The only exception is (d, m) = (5, 1).
- **Step 3, exact mod 4.** For each such d with deg P_d ≤ 12, it computes exactly in (Z/4)[x]/(P_d). Mod 2, m − α fails to be a square exactly when 4 | d. Mod 4, the only survivor is (d, m mod 4) = (5, 1).
- **Step 5.** The odd m in [3, 200000] passing the trace and parity tests are exactly 3, 11, and s² − 1 for even s.

Status: paper proof, checked step by step by a non-author agent with its own code. It was not checked by a human expert, and nothing here is in Lean.

## Literature

We could not find this theorem in the literature. This is a negative search result, not a priority claim.

- **Read:**
  - Parsons (1975), in full, and Parsons (1976, Aequationes).
  - Boza, arXiv:2409.12770 v1 and v2.
  - Radziszowski's survey DS1.
  - The Chen–Zhang–Zhang survey (2025).
  - Wu, Sun and Radziszowski (2015).
  - Philbrook and Peet, arXiv:2404.17514.
  - Davydov et al., arXiv:1203.0709.
- **Not read (abstracts or secondhand only):**
  - Zhang–Chen–Cheng (2017, both papers).
  - Parsons, JCTA 20 (1976).
  - Gropp (1992, 1993).
- **Boza's Remark 12.** He observes f(n) ≥ n + ⌈√n⌉ for n ≤ 82 (computational, not a theorem). If it held at n = m² + 2, the theorem would give f(m² + 2) = m² + m + 3 exactly.

## References

- L. Boza, Exact values and bounds for Ramsey numbers of C4 versus a star graph, arXiv:2409.12770 (v1 2024, v2 2026).
- T. D. Parsons, Ramsey graphs and block designs. I, *Trans. Amer. Math. Soc.* 209 (1975) 33–44.
- T. D. Parsons, *Aequationes Math.* 14 (1976) 167–189.
- S. P. Radziszowski, Small Ramsey numbers, *Electron. J. Combin.* Dynamic Survey DS1.
- X. Zhang, Y. Chen, T. C. E. Cheng, Some values of Ramsey numbers for C4 versus stars, *Finite Fields Appl.* 45 (2017) 73–85.
- OEIS A006672.
