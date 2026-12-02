# Herzog–Schönheim over A5: the slice lemma; r = 1260, 1680, 2772, 3024

*Status:* paper proofs and exact computations, checked by a non-author referee: own proofs, own code for every exact value, and GAP falsification over 19 groups (1,840 partitions, about 7 million slice-lemma checks, 0 failures). Not in Lean. Scripts and logs are in [slice/](slice/) (Python 3 standard library and GAP; run from that folder).

Status: **PARTIAL.** r = 1260, 1680, 2772 and 3024 are settled for F = A5 (every part contains F). r = 2520 stays open, and so does an infinite part of the family 2^a·3^b·7 (§3c). No tested idea closes every r.

Notation as in MIXED.md and SHELL.md §2. G is finite, F ⊴ G, Q = G/F is solvable, and r = |Q|. A coset partition G = ⊔ g_iH_i has indices d_i = h_i·l_i. X_i = g_iH_iF/F is a left coset of M_i = H_iF/F in Q, with |X_i| = r/h_i. For a set π of primes, n_π is the π-part of n, and π′ is the complementary set of primes.

## 1. The slice lemma (new; no distinctness, no condition on F)

**Fibre identity (F2).** For every y ∈ Q, Σ_{i : y ∈ X_i} 1/l_i = 1, with universal parts counted with l_i = 1. Hence for every Y ⊆ Q: Σ_i |X_i ∩ Y|/l_i = |Y|.

**Definition.** Part i is *π-local* if (h_i)_π > 1. Put Λ_π = Σ_{i π-local} 1/d_i.

**Lemma SL (slice lemma).** Let π be a set of primes and K a Hall π′-subgroup of Q (index r_π).
(a) Every part j that is not π-local meets every left coset xK in exactly |M_j|/r_π points.
(b) For every left coset xK: Σ_{i π-local} |X_i ∩ xK|/l_i = |K|·Λ_π.
(c) (SC_π) For every π-local part i: Λ_π ≥ 1/(l_i·(h_i)_{π′}).

*Proof.*
1. (a) Write X_j = gM_j. For m, m′ ∈ M_j, gmK = gm′K iff m⁻¹m′ ∈ M_j ∩ K. So X_j meets [M_j : M_j ∩ K] left cosets of K, each in |M_j ∩ K| points. M_j ∩ K is a π′-group, so |M_j ∩ K| ≤ |M_j|_{π′}, and [M_j : M_j ∩ K] ≥ |M_j|_π = r_π (part j is not π-local). There are only r_π left cosets of K. So X_j meets all of them, each in |M_j|/r_π points.
2. (b) Apply the fibre identity to Y = xK. By (a), the parts that are not π-local contribute Σ_j |M_j|/(r_π l_j) to every coset. So the π-local mass L(xK) = Σ_{i π-local} |X_i ∩ xK|/l_i is the same number L for every coset. Summing over the r_π cosets gives r_π·L = Σ_{i π-local} |X_i|/l_i = r·Λ_π. So L = |K|·Λ_π.
3. (c) Let S be a Hall π′-subgroup of M_i. By Hall's theorem (Q is solvable), S lies in some Hall π′-subgroup K of Q. Then M_i ∩ K is a π′-subgroup of M_i that contains S, so M_i ∩ K = S. Take x ∈ X_i. Then X_i ∩ xK = x(M_i ∩ K) has |M_i|_{π′} = r_{π′}/(h_i)_{π′} points. By (b) with this K, |K|·Λ_π ≥ |X_i ∩ xK|/l_i. Divide by |K| = r_{π′}. □

Remarks.
- SL uses only F2 and Hall's theorem. It holds with universal parts, with repeated indices and for any F. It does not use Sun's bound.
- SL is idea (3) in a corrected form. It slices Q by the cosets of a Hall π′-subgroup instead of an index-p subgroup. It is also idea (1): (b) is the multiplicity identity summed over a slice.
- Example (only for the computed r, where Lemma N rules out universal parts). A part with (l, h) = (6, 7) is a full coset of a 7-complement, so SC_7 gives Λ_7 ≥ 1/6. With distinct indices and no universal parts, Λ_7 ≤ L̄_7, and L̄_7 is 0.1105, 0.1084 and 0.1027 for r = 1260, 1680 and 2772 (`sc.log`). So the index 42 does not occur at these r. This is not a general claim: universal 7-local parts add 1/h to Λ_7.

## 2. Lemma N: the head 1 is forced (A5; computation)

**Lemma N.** Let F = A5 and r ∈ {1260, 1680, 2772, 3024}. For every triple of up-sets A, B ⊆ U ⊆ Div(r) with 1 ∉ U and U ≠ ∅:
W(Sh(A, B, U)) / max(π_r(U), π_r(A) + π_r(B)) ≤ ρ(r),
with ρ(1260) = 509/525, ρ(1680) = 449/450, ρ(2772) = 2753/2835 and ρ(3024) = 11231/11340. All are below 1.

*Proof (computation, `notone.py`, `notone_exact.py`, `notone.log`).* Write Sh = LC·U ∪ (LB·B ∖ LC·U) ∪ (5A ∖ LC·U). Put α_U = max_{∅≠A⊆U} W(5A ∖ LC·U)/π(A) and β_U = max_{∅≠B⊆U} W(LB·B ∖ LC·U)/π(B). Then the ratio is at most W(LC·U)/π(U) + max(α_U, β_U). This bound runs over all up-sets U ∌ 1: 8788 of them for 1260 and 2772, 11194 for 1680 and 5290 for 3024. It uses floats. Every U whose float bound exceeds 0.95 (0.98 for 1680 and 3024) is recomputed with exact Fractions. □

**Consequence.** For these r, Theorem 10 excludes every configuration with 1 ∉ U. So in any coset partition with distinct indices and J ≠ ∅, U = Div(r). Then ν ≥ π(U) = 1, so ν = 1 and T = Q: there are no universal parts.

For 2520 there are 59542 up-sets, so the same run is out of reach. Also U = ↑{2} has the ratio R(A5, 1260) > 1, because Sh(↑{2}) = 2·Sh(Div(1260)). So for 2520, 1 ∉ U is not excluded.

## 3. Theorem 13 (slice-constrained shell criterion)

Let F = A5, r with Lemma N, Λ = {5} ∪ LB ∪ LC, and Reps = {(l, h) : l ∈ Λ, h | r}. A pair (l, h) *represents* d = l·h.

**Exclusion fixpoint.** Start with E = ∅. Repeat until nothing changes:
- for each nonempty π ⊆ primes(r), put L̄_π = W{d : d has a representative in Reps ∖ E that is π-local};
- add to E every (l, h) with 1/(l·h_{π′}) > L̄_π for some π with h_π > 1.

**Claim.** In a coset partition with distinct indices and no universal parts (so T = Q, as Lemma N gives for our r), no part has (l_i, h_i) ∈ E.

*Proof.* Induction on the stage. Every part has l_i > 1, so (l_i, h_i) ∈ Reps. The indices of the π-local parts are distinct and each has a representative outside E. So Λ_π ≤ L̄_π. Then SC_π excludes every new pair. □

**Theorem 13.** Let C = {l·h : l ∈ LC, h | r, (l, h) ∉ E}. Suppose that for some t ≥ 0:

β(t) := W(C) + max_B [W(LB·B ∖ C) − t·π(B)] + max_A [W(5A ∖ C) − t·π(A)] + t < 1,

where A and B range over the up-sets of Div(r), and LB·B and 5A use only pairs outside E. Then every part of every coset partition of G with pairwise distinct indices contains F.

*Proof.* Suppose J ≠ ∅. By Lemma N, U = Div(r), ν = 1 and there are no universal parts, so the Claim applies. Every d_i lies in C ∪ (LB·B ∖ C) ∪ (5A ∖ C), with A, B as in Theorem 10, by the Claim. The d_i are distinct, so 1 = ν ≤ W(C) + W(LB·B ∖ C) + W(5A ∖ C). By fibre separation (Theorem 10, step 4), π(A) + π(B) ≤ ν = 1. So for t ≥ 0, ν ≤ W(C) + [W(LB·B ∖ C) − tπ(B)] + [W(5A ∖ C) − tπ(A)] + t ≤ β(t) < 1, a contradiction. □

### Results (`sc.py`, `sc.log`, exact Fractions)

| r | E (pairs) | excluded d | β(t), best t | verdict |
|---|---|---|---|---|
| 1680 = 2⁴·3·5·7 | (5,7), (6,7) | 35, 42 | 83/84 at t = 1/4 | **settled** |
| 2772 = 2²·3²·7·11 | 22 pairs, incl. (6,7), (6,11), (10,11), (12,11), (15,11) | 35, 42, 55, 66, 110, 132, 165, 198, 220, 264, 330, 385, 462 | 26303/27720 ≈ 0.9489 (the same for t = 1/5, 1/4, 1/3) | **settled** |
| 1260 = 2²·3²·5·7 | (5,7), (6,7) | 35, 42 | 1583/1575 ≈ 1.0051 | open here; settled in §3b |
| 3024 = 2⁴·3³·7 | (5,7), (6,7) | 35, 42 | 22243/22680 ≈ 0.9807 at t = 1/4 (`sc3024.log`) | **settled** |
| 2520 = 2³·3²·5·7 | (5,7), (6,7) | 35, 42 | 19561/18900 ≈ 1.0350 (U = Div(r) only) | open |

Independent check. The maximum sits at A = ∅, B = Div(r): β equals the B-full shell weight minus the excluded B/C indices. For 1680: 85/84 − 1/42 = 83/84. For 2772: (28528 − 2225)/27720 = 26303/27720, with excluded B/C indices 42, 66, 110, 132, 165, 198, 220, 264, 330, 462.

Mechanism. At 1680 the old slack was W(Sh) − 1 = 1/84 < 1/42. At 2772, SC_11 is strong: the fixpoint gives L̄_11 = 0.0293 (`sc.log`).

## 3b. r = 1260: the pointwise slice lemma

**Lemma P7.** Every solvable Q of order 1260 has a normal Sylow 7-subgroup P.

*Proof.* Let R = O_{7′}(Q) and Q̄ = Q/R. Then O_{7′}(Q̄) = 1, so the Fitting subgroup of Q̄ is the Sylow 7-subgroup P̄ (order 7), and Q̄/P̄ embeds in Aut(C7). So PR ⊴ Q. The chief factors of Q inside R have orders 2, 4, 3, 9 or 5, and 7 divides none of |GL(1,2)|, |GL(2,2)| = 6, |GL(1,3)|, |GL(2,3)| = 48, |GL(1,5)|. So P acts trivially on every factor of a Q-chief series of R. The action is coprime, so P centralizes R. Then PR = P × R, P is characteristic in PR, and P ⊴ Q. □

The same proof gives P ⊴ Q whenever r has no prime factor outside {2, 3, 5, 7}, 7 ∥ r, v₂(r) ≤ 2 and v₃(r), v₅(r) ≤ 5. The restriction on primes is needed: C29 ⋊ C7 is a counterexample. It fails for v₂(r) ≥ 3: C2³ ⋊ C7 is solvable.

**Lemma PSC (pointwise slice lemma).** Let P ⊴ Q with |P| = p prime and p ∥ r. Call part i local if p | h_i, and let ℓ(y) = Σ_{local i ∋ y} 1/l_i.
(a) ℓ is constant on each coset of P. A local part meets each coset of P in at most one point.
(b) Λ_p = E_{C ∈ Q/P}[ℓ_C] ≥ E_C[max_{local i : X_iP ∋ C} 1/l_i].
(c) In particular, if a local part (l₀, p) is used and a local part (l, p·h₀) has l < l₀, then Λ_p ≥ 1/l₀ + (1/l − 1/l₀)/h₀.

*Proof.* (a) A non-local part has |M_j|_p = p, so P ≤ M_j and X_jP = X_j. By the fibre identity, ℓ(y) = 1 − Σ_{non-local j ∋ y} 1/l_j, which is constant on yP. A local part has M_i ∩ P = 1, so two points gm, gm′ of X_i in one P-coset satisfy m⁻¹m′ ∈ M_i ∩ P = 1.
(b) If X_i meets C, then ℓ ≥ 1/l_i at that point, hence on all of C by (a). Average over the P-cosets.
(c) A part with h = p has [Q : M] = p and M ∩ P = 1, so it meets every P-coset. A part with h = p·h₀ meets exactly a fraction 1/h₀ of the P-cosets: its image in Q/P is a coset of index h₀. □

**Theorem 14.** For F = A5 and r = 1260, every part of every distinct-index coset partition contains F.

*Proof (case tree; `psc.py`, `tree1260.py`, `tree1260.log`).* Lemma N gives U = Div(r) and no universal parts, and Lemma P7 makes P normal. Split into cases on the local pairs with h = 7:
- (10,7) is used;
- (10,7) is not used, and (12,7) is used;
- neither is used, and (15,7) is used;
- none of the three is used.

In each case, run the exclusion fixpoint of §3 with one extra rule: Lemma PSC(c), with base (l₀, 7) the pair assumed used, excludes the pair (l, 7h₀) whenever 1/l₀ + (1/l − 1/l₀)/h₀ > L̄_7. Then bound ν by β(t) as in Theorem 13:

| case | L̄_7 at fixpoint | β(t) |
|---|---|---|
| (10,7) used | 0.0680 (< 1/10, so (10,7) is itself excluded) | 18301/18900 ≈ 0.968 |
| (10,7) unused, (12,7) used | 0.0557 | 2581/2700 ≈ 0.956 |
| (10,7), (12,7) unused, (15,7) used | 0.0256 | 1111/1200 ≈ 0.926 |
| (10,7), (12,7), (15,7) unused | 0.1105 | 3091/3150 ≈ 0.981 at t = 3/10 |

Every case gives ν < 1, which contradicts ν = 1. □

*Remark (referee).* In cases 1–3, SC_7 already excludes the base pair itself (Λ̄_7 = 2441/25200 < 1/10, 6043/75600 < 1/12 and 247/4725 < 1/15), so β is not needed there.

The chain in the first case:
1. ℓ ≥ 1/10 everywhere.
2. Lemma PSC(c) excludes (6, 7h₀) for h₀ ≤ 6 and (5, 7h₀) for h₀ ≤ 9.
3. The indices 126, 175 and 378 lose their only pairs. So L̄_7 drops below 1/10, and SC_7 excludes (10,7) itself.

GAP test of Lemma PSC (`psctest.g`, `psctest.log`): 530 random partitions of A5 × C14, A5 × (C7⋊C3), A5 × (C7⋊C6), A5 × S3 (p = 3) and 2.S5 × C7 (with F = SL(2,5); A5 has no non-split extensions, since Z(A5) = 1 and every outer automorphism lifts to S5), with 1500 P-coset checks of (a): 0 failures.

## 3c. The family r = 2^a·3^b·7 (MIXED.md §6: fails from 3024 on)

- r = 3024 = 2⁴·3³·7, the first member, is settled by Theorem 13 alone (Lemma N plus SC_7, which excludes 42).
- `fbgrid.py` (`fbgrid.log`) gives the B-full value W(Sh) − 1/42 = FB(2^a3^b)·8/7 − 1/42 for a ≤ 12 and b ≤ 8. It is at least 1 exactly for a ≥ 6 and b ≥ 5, and for a ≥ 8 and b = 4. The limit is (9/10)(8/7) − 1/42 = 211/210.
  - So Theorem 13 cannot settle these r: the B-full configuration is a valid input to it.
  - Below that frontier, Theorem 13 is expected to work. But each r needs its own Lemma N run, and those were not done (up-set counts grow fast).
- Lemma PSC would supply the missing 1/210. But it needs a normal Sylow 7-subgroup, and for v₂(r) ≥ 3 the Sylow 7-subgroup need not be normal (C2³ ⋊ C7 inside Q).
- **So the infinite part of the family stays open.** The gap is exactly the case where P is not normal. For that case: pass to Q/O_{7′}(Q), where P̄ is normal. The partition becomes a weighted exact cover with weights |M_i ∩ R|/(|R|·l_i). Lemma PSC then applies, but the weights of local parts with M_i ⊉ R shrink, so the bound weakens. Not finished.

**Corollary.** Let G^(∞) = A5 and [G : G^(∞)] ∈ {1260, 1680, 2772, 3024}. Then every part of every distinct-index coset partition of G contains A5. Hence there is no distinct-index coset partition with trivial common core (unconditional). For r = 1260 < 1440, G is HS unconditionally (Margolis–Schnabel Theorem A for G/F). For r = 1680, 2772 and 3024 (all ≥ 1440), G is HS if Menon's solvable theorem holds (unrefereed).

## 4. The three ideas: test results

**Idea 1 (multiplicity Sun).**
- The per-fibre identity summed by λ gives Σ_λ π(↑H_λ)/λ ≤ s(F)·ν. That is Theorem 9; it is not new.
- A "k-fold Sun bound" (aligned cosets minimize k-fold cover) is false for k ≥ 2: two disjoint cosets of one index-2 subgroup are a counterexample. The reverse inequality (aligned maximizes overlap) gives no more than the total mass.
- Test at 1260: `fake1260.py` builds an index set V (B-full shell minus 42, 200 and 12600) with ν = 1 = π(U). It satisfies Theorem 9 with equality (31/60), Theorem 10, and every single-part SC_π. **Fails at 1260.** The summed slice form (Lemma SL(b)) is the useful part.

**Idea 2 (universal parts in one up-set count).** At 1260, 1680 and 2772, Lemma N forces T = Q, so there are no universal parts and the idea has nothing to act on. **Fails alone (vacuous).** At 2520, U = ↑{2} has the exact ratio 463/450 = R(1260) (`up2.py`, `up2.log`), so universal parts can occur there.

**Lemma L (2520 is at least as hard as 1260).** Suppose N has F = N^(∞) ≅ A5, |N/F| = 1260, and a distinct-index coset partition N = ⊔ g_iH_i with some H_i ⊉ F. Then G = N × C2 has F = G^(∞), |G/F| = 2520, and the partition G = (N × {0}) ⊔ ⊔_i (g_i, 1)(H_i × {0}). Its indices are 2 and 2d_i. They are distinct, and 2 ≠ 2d_i because d_i ≥ 2. One part still does not contain F. So settling 2520 for all G settles 1260.

**Idea 3 (peel a prime p | m).**
- The literal form uses an index-p subgroup and robust Theorem 10 in each slice: (1 − c)ν_y ≤ excess_y. Averaged over the slices, it gives back Theorem 11's threshold c(F, r₀)·σ(m)/m < 1; for m = 7 the condition is c < 7/8, as before. At index level, nothing stops the duplicates from spreading evenly: each of the 7 slices gets the full r₀ = 180 shell plus a disjoint duplicate set of weight about 0.0997. This is a hand argument, not a computed witness; `fake1260.py` is the computed witness for the stronger SC system. **Fails at all four r.**
- Corrected form, Lemma SL: Hall π′-slices with uniform local mass and a heavy part per slice. **It settles 1680 and 2772.** At 1260 the single-part system (Theorem 13) fails, because `fake1260.py` satisfies every single-part SC_π. SL(b) with several parts in one slice was not tested as a system. At 2520 Theorem 13 fails (β ≈ 1.035 even with U = Div(r)).

**Why 1260 resists (hand analysis of the B-full case A = ∅; not computed as a system).** After E = {(5,7), (6,7)}, the slack is 8/1575 ≈ 0.0051 (computed). The rest is by hand. Every d ≤ 196 of the shell is used. Λ_7 ∈ [0.0997, 0.1048]. Index 70 must be the pair (10,7), because with A = ∅ its other pair 5·14 is unavailable. A two-level slice (the coset of (10,7), then SC_5 for (6,5)) leaves about 0.003 of room. The configuration can also avoid (6,5) by representing 30 as (30,1), (15,2) or (10,3).

**Second round (done).** The pointwise idea (normal Sylow 7-subgroup) settles 1260: §3b. The fibre-level A5 idea was not needed and not tried.

## 5. Tests

`sctest.g` (GAP 4, `-o 3g`, seed 2741; log `sctest.log`) runs random coset partitions with repeated indices allowed, so it tests SL as stated:
- Groups: A5 × S3, A5 × A4, A5 × (C7⋊C3), A5 × C14, S5 × S3 (Q = D12), A5 × S4, 2.S5 × C3 and 2.S5 × C7. Here 2.S5 = SmallGroup(240, k) is the group with derived subgroup SL(2,5) and no complement (non-split).
- Total: 870 partitions and 138,409 checks.
- Checks: for every π, every conjugate Hall π′-subgroup K and every left coset xK, the uniform-mass identity (b), and SC_π (c) for every π-local part.
- Result: 0 failures. The minimum SC slack is 0, so (c) is tight.
- Caveat: distinct-index partitions do not occur at these orders, so the tests check the inequalities, not the conclusion.

## References

Full list: [SHELL.md](SHELL.md#references). "Menon x.y" refers to:

- [Menon] M. Menon, The Herzog–Schönheim conjecture for solvable groups, preprint (unrefereed), arXiv:2611.11002v1, 7 Nov 2026. [arXiv:2611.11002](https://arxiv.org/abs/2611.11002). Lean source: github.com/Jostamon/erdos274-hs-solvable.
