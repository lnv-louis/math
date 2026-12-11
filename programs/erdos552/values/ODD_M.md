# R(C4, K_{1,n}) at n = m² + 2 for odd m

Write f(n) = R(C4, K_{1,n}). Then f(n) > N exactly when some C4-free graph on N vertices has minimum degree at least N − n. At n = m² + 2, Parsons' upper bound gives f(m² + 2) ≤ m² + m + 4.

## Theorem

Let m ≥ 5 be odd, with m ≠ 11 and m + 1 not a perfect square. Then f(m² + 2) ≤ m² + m + 3.

For even m ≥ 4 the same bound holds by parity. This is a special case of Boza's Theorem 5 (arXiv:2409.12770v1); see [STAR_VALUES.md](STAR_VALUES.md), Theorem 1.

- **Not covered:** m = 11 and odd m with m + 1 = s² (m = 15, 35, 63, 99, …). These cases are undecided.
- **Known failure:** at m = 3 (= 2² − 1) the bound really fails, since f(11) = 16 (OEIS A006672).
- **Earlier cases:** m = 5 gives f(27) ≤ 33, which is Boza's Theorem 10 (v2), proved there by an edge count. [STAR_VALUES.md](STAR_VALUES.md), Theorem 2, is the case m ∈ {7, 9}. It gives f(51) = 59 and f(83) = 93.
- **Exact values:** with a polarity-graph construction this gives f(q² − 2q + 3) = q² − q + 3 for q = 2^r with r odd, r ≥ 3. For example f(963) = 995. See the Corollary below.
- **Other instances:** m = 13 gives f(171) ≤ 185, and m = 17 gives f(291) ≤ 309. Their lower bounds are open.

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
  - *Field equation.* In a residue field, write c ∈ F₂ for (m − 3)/2 mod 2 and b = ᾱ_h, so b² = ā. Then b² + b = c, so b ∈ F₄ and ā ∈ F₄. Now ζ̄ is a root of x² − āx + 1, so ζ̄ ∈ F₁₆. As ζ̄ has order d, d | 15.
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

## Exact values for m = 2^r − 1, r odd

**Lemma (lower bound).** Let q = 2^r ≥ 4. There is a C4-free graph on q² − q + 2 vertices with minimum degree q − 1. Hence f(q² − 2q + 3) ≥ q² − q + 3.

*Proof.*

- **The polarity graph.** Let ER_q have the points of PG(2, q) as vertices, with u ~ v iff u ≠ v and u·v = xx′ + yy′ + zz′ = 0. Two distinct points have exactly one point in u^⊥ ∩ v^⊥, so ER_q is C4-free.
- **Absolute points.** Since q is even, u·u = (x + y + z)². So the absolute points (u·u = 0) form the line ℓ: x + y + z = 0. Its pole is p = (1 : 1 : 1), and p·p = 1, so p is not absolute. A non-absolute point has degree q + 1.
- **Delete ℓ and p.** Take a remaining point v. It is non-absolute and v ≠ p, so v^⊥ ≠ ℓ meets ℓ in one point. Also v is not adjacent to p, since v ∉ ℓ = p^⊥. So v has degree q in what remains, which is q² − 1 points.
- **Delete q − 3 more points.** Take a line L through p. It meets ℓ in one point, so it has q − 1 points outside ℓ ∪ {p}. Delete any q − 3 of them.
  - Suppose a remaining v were adjacent to two deleted points u, u′ of L. Then v ∈ u^⊥ ∩ u′^⊥, so v is the pole of L.
  - But p ∈ L puts the pole of L on p^⊥ = ℓ, and ℓ was deleted.
  - So each remaining point loses at most one more neighbour.
- **Count.** There are q² + q + 1 − (q + 1) − 1 − (q − 3) = q² − q + 2 points left, with minimum degree at least q − 1. With n = q² − 2q + 3 we get N − n = q − 1, so f(n) > q² − q + 2. ∎

**Corollary.** For q = 2^r with r odd and r ≥ 3,

  f(q² − 2q + 3) = q² − q + 3.

*Proof.* Put m = q − 1, so q² − 2q + 3 = m² + 2 and q² − q + 3 = m² + m + 3. Then m is odd and m ≥ 7. Also m ≠ 11, and m + 1 = 2^r is not a square because r is odd. The Theorem gives the upper bound and the Lemma the lower bound. ∎

| r | q | f(q² − 2q + 3) |
| --- | --- | --- |
| 3 | 8 | f(51) = 59 (as in [STAR_VALUES.md](STAR_VALUES.md)) |
| 5 | 32 | f(963) = 995 |
| 7 | 128 | f(16131) = 16259 |

For even r the Lemma still gives f(q² − 2q + 3) ≥ q² − q + 3, but m = q − 1 = s² − 1 is not covered by the Theorem. So f(q² − 2q + 3) ∈ {q² − q + 3, q² − q + 4}. At q = 4 the larger value holds, since f(11) = 16.

- **Background.** The Zhang–Chen–Cheng (2017) abstract lists f((q − 1)² + t) = (q − 1)² + q + t for q ≥ 4 even and t = 1, 0, −2. The Corollary is t = 2 for q = 2^r with r odd. Their abstract also builds a C4-free graph on q² − 1 vertices; we have not seen whether it is the same graph as ER_q minus ℓ and p.
- **Erdős #552(ii).** Here f(n) = n + q > n + √n, so these values give no saving for #552(ii).

## Remark: the case m = 11

Compute tr A³ in two ways.

- **From the spectrum.** The even factors Q_d contribute 0, so tr A³ = k³ + s³(a − b) = k(k² − s²).
- **From Step 1.** A³ = mA + kJ − AC, so tr A³ = kN − tr(AC).
- **Comparing.** tr(AC) = k(2 − μ). At m = 11 (μ = 2) this is 0. So no edge of G joins two C-adjacent vertices, and by Step 1 every edge of G lies in exactly one triangle.

A graph for m = 11 would be 12-regular and C4-free on 135 vertices. We have neither found one nor excluded it.

**Structure.** Such a graph is the collinearity graph of a partial linear space with 135 points and 270 lines.

- **Lines.** By the remark, N(v) is a perfect matching of 6 edges. So the triangles are lines of 3 points, and each point is on 6 lines.
- **Girth.** Two lines meet in at most one point, and no 3 or 4 lines close a cycle: a cycle of 3 lines gives an edge in two triangles, and a cycle of 4 gives a C4. So the incidence graph has girth at least 10.
- **Distances.** A C-pair has no common neighbour and, as tr(AC) = 0, is not adjacent. So each point v has 12 points at distance 1 and 120 at distance 2 (Step 1). Each C-neighbour w of v has a neighbour other than v's second C-neighbour, and that neighbour is within distance 2 of v. So both C-neighbours are at distance exactly 3.
- **Count.** A generalized pentagon of order (2, 5) would have 1 + 12 + 120 = 133 points. It does not exist: a generalized n-gon with n odd has s = t, and its collinearity graph would need A² = 11I + J, which fails the trace test. So the m = 11 graph has the same local counts as a generalized pentagon of order (2, 5), plus 2 points at distance 3 from each point.

**No Cayley graph.** Here H is a group; G is still the graph. If Cay(H, S) is C4-free and s, t ∈ S commute with t ∉ {s, s⁻¹}, then 1, s, st = ts, t is a C4. So S meets each abelian subgroup in at most one pair {s, s⁻¹}.

- By Sylow, both Sylow subgroups of a group H of order 135 are normal, so H = P × Z₅ with |P| = 27.
- If P is abelian, H is abelian and S has at most 2 elements.
- If P is nonabelian, a central s would commute with all of S, so |S| ≤ 2. Otherwise s lies in one of the 4 abelian subgroups C_P(x) × Z₅ (x ∉ Z(P)) that cover the non-central elements. So |S| ≤ 8 < 12.

An exhaustive search over symmetric S in Heis(3) × Z₅ and (Z₉ ⋊ Z₃) × Z₅ agrees: no S of size 8, 10 or 12 has all |S|(|S| − 1) products st (t ≠ s⁻¹) distinct and different from 1. The largest such S has size 6. A vertex-transitive non-Cayley graph is not excluded.

## Remark: the case m = 15

Here n = 227, N = 243 and k = 16. The Lemma at q = 16 gives f(227) ≥ 243, so f(227) ∈ {243, 244}. A 16-regular C4-free graph G on 243 vertices would give f(227) = 244. We have neither found one nor excluded it.

**Structure.** Here μ = −1 and s = 4, so tr(AC) = k(2 − μ) = 48 and tr A³ = 3840.

- **Triangles.** An edge uv has 1 − C_uv common neighbours. So an edge that is not a C-pair lies in exactly one triangle, and an edge that is a C-pair (a *bare* edge) lies in none. There are tr(AC)/2 = 24 bare edges and 640 triangles.
- **Bare edges.** Let b(v) be the number of bare edges at v, so b(v) ≤ 2. The other 16 − b(v) neighbours of v pair up into triangles, so b(v) is even. If b(v) = 2, both C-neighbours w of v have b(w) ≥ 1, so b(w) = 2.
- **Conclusion.** The 24 bare edges are exactly the C-edges of some C-cycles of total length 24. With them removed, G is the collinearity graph of a partial linear space with lines of size 3.

**No Cayley graph.** Abelian groups are out, as for m = 11. [cayley_tables.g](cayley_tables.g) writes the tables of the 60 nonabelian groups of order 243 (GAP SmallGroups), and [cayley_search.c](cayley_search.c) searches each one exhaustively. No inverse-closed S of size 16, or even 14, has all |S|(|S| − 1) products st (t ≠ s⁻¹) distinct and different from 1. Size 12 occurs in 21 of the 60 groups, and no group allows more. A second implementation, written by a non-author agent, agrees.

## Cycle traces and vertex-transitivity

Keep the notation of the proof, with m ≥ 5 and one square case: m − μ* = s². Let D_j = 2T_j(C/2), where T_j is the Chebyshev polynomial. On a C-cycle of length L, D_j has (u, x) entry equal to the number of signs ε = ±1 with x at position u + εj (mod L) along the cycle. So D_j ≥ 0, and D_j = 0 between different cycles.

**Lemma.** For j ≥ 1, tr(A·D_j) = k(2 − 2T_j(μ*/2)).

*Proof.* A and C share an eigenbasis, so tr(A·D_j) = Σ θ·2T_j(μ/2) over the common eigenvalues. The vector **1** gives 2k. Each θ fixes μ = m − θ², so the θ-eigenspace of A on **1**⊥ lies in the μ-eigenspace of C. For every μ other than μ*, θ and −θ have the same multiplicity (Step 3 for irrational μ; for rational non-square μ the two roots are conjugate), so these terms cancel. The square case gives 2T_j(μ*/2)·s(a − b) = −k·2T_j(μ*/2), since s(a − b) = −k. ∎

**m = 11 (μ* = 2).** Every tr(A·D_j) is 0. So no edge of G joins two vertices of the same C-cycle.

**m = 15 (μ* = −1).** tr(A·D_j) is 0 if 3 divides j, and 3k = 48 otherwise. At j = 1 this is 2·24, twice the number of bare edges.

**Theorem (m = 15 is not vertex-transitive).** A graph for m = 15 is not vertex-transitive.

*Proof.* C is defined by G (pairs with no common neighbour), so every automorphism of G preserves C and the number b(v) of bare edges at v. By the m = 15 remark, b(v) = 2 on exactly 24 of the 243 vertices and b(v) = 0 on the rest. ∎

**m = 11, vertex-transitive.** Then all C-cycles have the same length L, and there are c = 135/L of them. The eigenvalue μ = 2 of C has multiplicity c − 1 = a + b on **1**⊥, and b − a = 4. So c is odd and c ≥ 5, which gives L ∈ {3, 5, 9, 15, 27}. This case is open.

## Checks

[check_odd_m.py](check_odd_m.py) is pure Python and runs in about 7 s (`python3 -B check_odd_m.py`). It corroborates Steps 3 and 5 and the Lemma; it is not part of the proofs.

- **Step 3, split primes.** For odd m ≤ 20001 and d ≤ 300 with φ(d) ≥ 4, it certifies that m − α is a non-square modulo a split prime. The only exception is (d, m) = (5, 1).
- **Step 3, exact mod 4.** For each such d with deg P_d ≤ 12, it computes exactly in (Z/4)[x]/(P_d). Mod 2, m − α fails to be a square exactly when 4 | d. Mod 4, the only survivor is (d, m mod 4) = (5, 1).
- **Step 5.** The odd m in [3, 200000] passing the trace and parity tests are exactly 3, 11, and s² − 1 for even s.
- **Lemma.** For q = 4, 8, 16, 32 it builds the graph and checks the vertex count, minimum degree q − 1, and C4-freeness.

Status: paper proofs. Two non-author agents checked them step by step: one checked an earlier draft of Steps 0–5 with its own code, and one checked this text by hand. The Lemma's construction was re-checked with independent code. It was not checked by a human expert, and nothing here is in Lean.

## Literature

We could not find this theorem in the literature. This is a negative search result, not a priority claim.

- **Read:**
  - Parsons (1975), in full, and Parsons (1976, Aequationes): Ramsey sections in full, the rest skimmed.
  - Boza, arXiv:2409.12770 v1 and v2.
  - Radziszowski's survey DS1.
  - The Chen–Zhang–Zhang survey (2025).
  - Wu, Sun, Zhang and Radziszowski (2015), in full.
  - Wu, Sun and Radziszowski (2015): preprint, theorem list and Table 2 only.
  - Philbrook and Peet, arXiv:2404.17514.
  - Davydov et al., arXiv:1203.0709.
- **Not read (abstracts or secondhand only):**
  - Zhang–Chen–Cheng (2017, both papers).
  - Parsons, JCTA 20 (1976).
  - Gropp (1992, 1993).
- **The exact values.** We did not find f(q² − 2q + 3) = q² − q + 3 in the sources read. The Lemma's construction is a standard deletion from ER_q, and we make no claim that it is new. Parsons (1976, Aequationes, §7) deletes points from the polarity graph for q = 2^a at n = q² − k with k ≤ q − 1 or k = q + 1. Our case is k = 2q − 3. The full Zhang–Chen–Cheng papers and Parsons' JCTA paper (1976), which we did not read, may contain it.
- **Boza's Remark 12 (v2).** He observes f(n) ≥ n + ⌈√n⌉ for n ≤ 82 (computational, not a theorem). If it held at n = m² + 2, the theorem would give f(m² + 2) = m² + m + 3 exactly.

## References

- L. Boza, Exact values and bounds for Ramsey numbers of C4 versus a star graph, arXiv:2409.12770 (v1 2024, v2 2026).
- T. D. Parsons, Ramsey graphs and block designs. I, *Trans. Amer. Math. Soc.* 209 (1975) 33–44.
- T. D. Parsons, Graphs from projective planes, *Aequationes Math.* 14 (1976) 167–189.
- S. P. Radziszowski, Small Ramsey numbers, *Electron. J. Combin.* Dynamic Survey DS1.
- X. Zhang, Y. Chen, T. C. E. Cheng, Some values of Ramsey numbers for C4 versus stars, *Finite Fields Appl.* 45 (2017) 73–85.
- OEIS A006672.
