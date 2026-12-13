# Cayley graphs on groups with central commutator subgroup Z2 × Z2

Status: **PROVED on paper**; rechecked by two non-author agents (REVIEWS.md). §5 is checked abstractly (P4) and end to end in groups of order 2592 and 7776 (P3). Theorem B handles non-tight generating sets (§4). Lemma 5.2 together with Proposition 5.1 handles tight ones (§5). TESTS.md records the computer checks; GRAVEYARD.md lists dead ends.

## Statements

**Theorem A (target).** Let G be a finite group with G' ≅ Z2 × Z2 and G' ≤ Z(G). Then every connected Cayley graph Cay(G; S) has a Hamiltonian cycle.

Notation for the rest of the paper:
- Since G' ≤ Z(G), G is nilpotent (Morris 1703.06377, Lem 2.14). So G = P × A, with P the Sylow 2-subgroup and A the product of the odd Sylow subgroups.
- G' is a 2-group, so A is abelian and central, and G' = P'.
- For s ∈ G, write s = s_P s_A with s_P ∈ P and s_A ∈ A.

**Definition (tight).** An irredundant generating set S of G is *tight* if both of the following hold:
1. [s, s'] ≠ e for all distinct s, s' ∈ S;
2. for every s ∈ S, the P-parts { u_P : u ∈ S ∖ {s} } still generate P.

**Theorem B.** Let G be as in Theorem A and let S be an irredundant generating set of G that is not tight. Then Cay(G; S) has a Hamiltonian cycle.

**Remark C (size of the tight case).** The tight case of §5 cannot occur when Σ_{p odd} d(G_p) ≤ d(G_2), where d(X) is the minimum number of generators of X. In particular it cannot occur when:
- G is a 2-group, or
- the odd part of G is cyclic of prime-power order, or
- |G| < 2592.

*Proof.* It is enough to show that no irredundant generating subset S0 is tight.

Suppose S0 is tight, and put V = P/Φ(P), an F2-space of dimension d = d(P).
- **|S0| ≥ d + 1.** The images of S0 in V span V, and by condition 2 none of them is needed to span. So they are not a basis, and |S0| ≥ d + 1.
- **Each s ∈ S0 is essential in some A_p.** Condition 2 says the P-parts of S0 ∖ {s} still generate P. Since S0 is irredundant, S0 ∖ {s} does not generate G. Elements of coprime order generate separately (⟨t⟩ ⊇ ⟨t_P⟩, ⟨t_A⟩), so the A-parts of S0 ∖ {s} do not generate A. Therefore, for some odd prime p, the p-part of s is not in the span of the p-parts of S0 ∖ {s} in A_p/Φ(A_p).
- **Counting.** Fix p. The elements that are essential at p have p-images that are linearly independent in A_p/Φ(A_p), so there are at most d(A_p) of them. Hence |S0| ≤ Σ_p d(A_p).

Together these give Σ_p d(A_p) ≥ d + 1. That contradicts the hypothesis.

For the order bound: P' ≅ Z2 × Z2 forces d(P) ≥ 3, since a 2-generated class-2 group has cyclic commutator subgroup. So the tight case needs Σ_p d(A_p) ≥ 4, hence |A| ≥ 3^4. Also |P| = |V|·|Φ(P)| ≥ 2^3·|P'| = 32. So |G| ≥ 32 · 81 = 2592. The bound is sharp: SmallGroup(32, 27) × C3^4 has a tight S (TESTS.md §2b). ∎

## 1. Cited results (exact statements used)

**[M] D. W. Morris, *Cayley graphs with commutator subgroup of order 2p are hamiltonian*, arXiv:1703.06377.**
- **Def 2.5 and Lem 2.6.** If N is an abelian normal subgroup and C = [Nv](s_i) is a cycle in Cay(G/N; S), its voltage ΠC = v(∏ s_i)v^{-1} lies in N. Moreover Π(gC) = g(ΠC)g^{-1}, which equals ΠC here since N is central, and Π(−C) = (ΠC)^{-1}.
- **Lem 2.8 (Factor Group Lemma).** Suppose N is a cyclic normal subgroup, (s_i)_{i=1}^m is a Hamiltonian cycle in Cay(G/N; S), and its voltage generates N. Then (s_1, …, s_m)^{|N|} is a Hamiltonian cycle in Cay(G; S).
- **Lem 2.14.** If G' ⊆ Z(G), then G is nilpotent.
- **Thm 1.1 (Marušič, Durnberger).** If |G'| is prime, every connected Cayley graph on G is Hamiltonian. (Cited only as context.)

**[GM] E. Ghaderpour and D. W. Morris, *Cayley graphs on nilpotent groups with cyclic commutator subgroup are hamiltonian*, arXiv:1111.6216.**
- **Notation 2.2 and Defn 2.3.** G is nilpotent, N ⊇ G' is cyclic, S is a minimal generating set (no proper subset generates). V_k is the set of voltages of oriented Hamiltonian cycles in Cay(G_k/N; S_k) that *cover* S_k^{±1}. Covering means that for each s ∈ S_k there is an edge labelled s and a different edge labelled s^{-1}.
- **Lem 2.5.** If α_ℓ^1 or α_ℓ^{2+} holds, then there is a Hamiltonian cycle in Cay(G/N; S) whose voltage generates N. The proof takes this cycle to be an element of V_ℓ, so the cycle covers S^{±1}.
- **Prop 6.2.** Assume |N| is square-free, ℓ ≥ 3 and |G'| is even. Then α_ℓ^1 holds if some pair s ≠ t in S has |[s,t]| odd; otherwise α_ℓ^{2+} holds.
- **Lem 3.3 (Keating–Witte).** If |G_2| is even, then Cay(G_2/N; S_2) has a Hamiltonian cycle whose voltage generates G_2'. Our Lemma 3.1 reproves the case needed here, with an explicit cycle and an explicit voltage.

**GM-consequence (used below).** Let L be a finite nilpotent group with |L'| = 2. Let T be an irredundant generating set of L with |T| ≥ 3, whose elements have distinct images in L/L'. The GM hypotheses then hold with N = L':
- N has order 2, so it is square-free;
- |L'| is even;
- ℓ = |T| ≥ 3.

So [GM, Prop 6.2] gives α_ℓ^1 or α_ℓ^{2+}, and [GM, Lem 2.5] gives a Hamiltonian cycle D in Cay(L/L'; T) whose voltage generates L'.

Every label of T occurs in D. If some s ∈ T were missing, D would be a connected spanning subgraph of Cay(L/L'; T∖{s}), so T∖{s} would generate L/L', and hence L, since L' ≤ Φ(L). That contradicts irredundance. Covering is therefore not needed.

(Read of [GM]: §2, Prop 3.1–3.4, Prop 4.1, Prop 5.4, §6. Def 5.1–Cor 5.3 were skimmed only.)

## 2. Group-theoretic setup

Fix G with G' = {e, y1, y2, y3} ≅ Z2 × Z2 and G' ≤ Z(G).

**Lemma 2.1.**
1. [xy, w] = [x, w][y, w] and [x, w]^2 = e = [x^2, w]. Hence β(x, w) := [x, w] is an alternating bi-additive map G × G → G'. It factors through V = P/Φ(P), and it is trivial on A.
2. G' = ⟨[s, t] : s, t ∈ S⟩ for any generating set S.
3. G' ≤ Φ(G). Therefore T ⊆ G generates G if and only if its image in G/G' generates G/G'. In particular, an irredundant S stays irredundant modulo any N ≤ G'. (This holds only for the whole group G; see the Changelog, F1.)

   **3'.** Let S be irredundant, N ≤ G', and B ⊆ S. Then:
   - (a) b ∉ ⟨B∖{b}⟩N for every b ∈ B;
   - (b) the elements of B have distinct nontrivial images in G/G'.

   *Proof.* (a) If b ∈ ⟨B∖{b}⟩N, then ⟨S∖{b}⟩N ∋ b, so ⟨S∖{b}⟩N = G. Since N ≤ Φ(G), ⟨S∖{b}⟩ = G, which contradicts irredundance. (b) is the same argument with N = G'.
4. If S is irredundant, then |S| ≥ 3.
5. If S is irredundant and c ∈ S, then |G : ⟨S∖{c}⟩G'| is even if and only if the P-parts of S∖{c} do not generate P.

*Proof.*
1. This is the class-2 identity [xy, w] = [x, w]^y [y, w], with G' central and of exponent 2. Since Φ(P) = P'P^2 and squares are central, β factors through V.
2. Bilinearity.
3. G is nilpotent, so G' ≤ Φ(G).
4. If S = {a, b}, then G' = ⟨[a, b]⟩ is cyclic.
5. G/G' = P/P' × A. The index splits as the 2-part times the odd part, and the 2-part is 1 exactly when the P-parts of S ∖ {c} generate P modulo P', that is, generate P. ∎

For z ∈ G' ∖ {e} put N = ⟨z⟩ and Q = G/N, and write x ↦ x̃ for the quotient map. Q' = G'/N has order 2 and is central. All voltages below are voltages of cycles in Cayley graphs on subgroups of Q. Each is an element of N, computed as a product of labels in G.

**Lemma 2.2 (rotation invariance).** If C is a closed walk in Cay(Q; S), its voltage (which lies in N) does not depend on the starting vertex.

*Proof.* Changing the starting vertex conjugates the product, and N is central. [M, Lem 2.6(1)], [GM, Remark 3.6] ∎

## 3. Building blocks in Q = G/N

### 3.1 The comb (base for a two-element generating set)

**Lemma 3.1.** Let a, b ∈ G with [a, b] = y ∉ N. Let M = ⟨a, b⟩G'/G' ≤ G/G', let n = |aG'| be the order of the image of a, and let m = |M : ⟨aG'⟩|. Then:
1. n and m are even and at least 2.
2. The word

   D = ( b^{m−1}, (a, b^{−(m−2)}, a, b^{m−2})^{(n−2)/2}, a, b^{−(m−1)}, a^{−(n−1)} )

   is a Hamiltonian cycle in Cay(M; a, b) with voltage ΠD = y.
3. The word D² (D followed by D) is a Hamiltonian cycle in Cay(⟨a,b⟩N/N; a, b) with voltage e. It has at least 4 edges labelled a^{±1} and at least 4 labelled b^{±1}.

*Proof.*
1. a^n ∈ G' ≤ Z(G), so e = [a^n, b] = y^n. Since y ≠ e, n is even. Likewise b^m ∈ ⟨a⟩G', say b^m = a^k g' with g' ∈ G'. Then y^m = [a, b^m] = [a, a^k g'] = e, so m is even. Both are at least 2 because y ≠ e.
2. *Hamiltonian.* The set {a^i b^j : 0 ≤ i < n, 0 ≤ j < m} is a transversal of M: an equality a^i b^j = a^{i'} b^{j'} forces m | j − j', hence j = j' and then i = i'. The walk runs up column 0, snakes through columns 1, …, n−1 in rows 1, …, m−1, comes down column n−1 to row 0, and returns along row 0. So it visits every grid point exactly once.

   *Voltage.* The word has exponent sum 0 in a and in b. Moving every a-letter to the left of every b-letter, each b-letter passed by a later a-letter contributes [b^{±1}, a^{±1}] = y (Lemma 2.1(1)). So ΠD = y^I, where I is the number of pairs (b-letter, later a-letter). Count by blocks:
   - b^{m−1} precedes all 2n−2 a-letters: (m−1)(2n−2) pairs, which is even.
   - Each block b^{±(m−2)} has m−2 letters, an even number.
   - The final b^{−(m−1)} precedes the n−1 letters of a^{−(n−1)}: (m−1)(n−1) pairs, which is odd.

   So I is odd and ΠD = y. (Checked by computer for every case in TESTS.md.)
3. The group ⟨a,b⟩N contains y and z, hence G', and its quotient by G'/N is M. Since ΠD = y generates (⟨a,b⟩N ∩ G')/N = G'/N, which is cyclic and normal, the Factor Group Lemma [M, Lem 2.8] makes D² Hamiltonian. Its voltage is (ΠD)^2 = y^2 = e. For the counts, D has 2n−2 ≥ 2 letters a^{±1} and 2(m−1) + (n−2)(m−2) ≥ 2 letters b^{±1}, and D² doubles them. ∎

### 3.2 Connected sums in Q

**Definition 3.2 (cf. [M, Defn 3.10]).** Let X and Y be vertex-disjoint oriented cycles in Cay(Q; S). Let g ∈ Q and σ, τ ∈ S^{±1} with [σ, τ] ∈ N. Suppose X contains the oriented edge [g](τ) and Y contains the oriented edge [gστ](τ^{-1}). Then X #_τ^σ Y is obtained by:
- deleting these two edges, and
- inserting [g](σ) and [gστ](σ^{-1}).

The 4-cycle g, gτ, gστ, gσ exists in Q because σ̃ and τ̃ commute ([σ, τ] ∈ N). This is the only place where the condition [σ, τ] ∈ N is used. In G/G' the same square always closes; in Q it closes only for these pairs.

**Lemma 3.3.** X #_τ^σ Y is an oriented cycle on V(X) ∪ V(Y), and

  Π(X #_τ^σ Y) = ΠX · ΠY · [σ, τ].

*Proof.* Read X from gτ; it ends with the deleted letter τ, and its other letters x_1 ⋯ x_{L−1} multiply to ΠX·τ^{-1} (Lemma 2.2). Read Y from gσ; it ends with τ^{-1}, and its other letters multiply to ΠY·τ. The new cycle reads (x_1, …, x_{L−1}, σ, y_1, …, y_{L'−1}, σ^{-1}). Its product is ΠX τ^{-1} σ ΠY τ σ^{-1} = ΠX ΠY [τ, σ^{-1}] = ΠX ΠY [σ, τ], using centrality of N and Lemma 2.1(1). (This is [M, Lem 3.12] with the conjugation trivial.) ∎

### 3.3 The ladder over a cyclic extension

**Lemma 3.4 (Ladder).** Let H ≤ Q be a subgroup containing Q', let σ ∈ S with σ̃ ∉ H, and let m = |⟨H, σ̃⟩ : H| (so m ≥ 2). Let C be an oriented Hamiltonian cycle in Cay(H; S_H) with S_H ⊆ S and voltage v ∈ N. Call an edge of C *usable* if its label λ satisfies [σ, λ] ∈ N; its *type* is 0 if [σ, λ] = e and 1 if [σ, λ] = z. Let p_1, …, p_{m−1} be usable edges of C with p_i ≠ p_{i+1} for all i. Then there is a Hamiltonian cycle C⁺ in Cay(⟨H, σ̃⟩; S_H ∪ {σ}) with

  ΠC⁺ = v^m · z^{#{i : p_i has type 1}}.

Every label class that occurs at least twice in C occurs at least twice in C⁺. The new label σ^{±1} occurs 2(m−1) ≥ 2 times in C⁺: each link inserts two σ-edges, and no σ-edge is deleted at this level.

*Proof.*
- **Cosets.** H ⊇ Q' is normal in Q, and ⟨H, σ̃⟩/H is cyclic of order m, generated by σ̃H. So the cosets σ̃^i H for 0 ≤ i < m are distinct and cover ⟨H, σ̃⟩.
- **Translates.** Put X_0 = C, y_0 = e, ε_0 = +. Inductively, X_{i−1} contains all of ε_{i−1}y_{i−1}C except the copy of p_{i−1}, and the edge p_i of C has endpoints h, hλ (h ∈ H). Its copy in ε_{i−1}y_{i−1}C is an oriented edge [g](τ):
  - if ε_{i−1} = +, then g = y_{i−1}h and τ = λ;
  - if ε_{i−1} = −, then g = y_{i−1}hλ̃ and τ = λ^{-1}.

  Set y_i = y_{i−1} h σ̃ h^{-1}, so that y_i h = y_{i−1} h σ̃, and set ε_i = −ε_{i−1}. Then ε_i y_i C contains [gστ](τ^{-1}):
  - if ε_{i−1} = +, then y_i h = gσ̃. So y_iC contains [gσ](λ) = [gσ](τ), and its reverse −y_iC contains [gστ](τ^{-1});
  - if ε_{i−1} = −, then gσ̃τ̃ = y_{i−1}hλ̃σ̃λ̃^{-1} = y_{i−1}hσ̃ = y_i h, because λ̃ and σ̃ commute in Q. So +y_iC contains [y_i h](λ) = [gστ](τ^{-1}).

  Since h σ̃ h^{-1} ∈ σ̃H (H is normal), y_i ∈ σ̃^i H. So the translates lie in distinct cosets and are vertex-disjoint. Put X_i = X_{i−1} #_τ^σ ε_i y_i C.
- **The edge still exists.** The required edge of ε_{i−1}y_{i−1}C is still present in X_{i−1}: that translate has lost only the copy of p_{i−1}, and p_i ≠ p_{i−1}.
- **Result.** C⁺ = X_{m−1} is Hamiltonian on ⟨H, σ̃⟩. By Lemma 3.3 and Lemma 2.6, Π(±yC) = v^{±1} = v and [σ, λ^{-1}] = [σ, λ]. This gives the voltage formula.
- **Label count.** Each of the m translates carries at least 2 edges of the label class, and the m−1 connected sums delete at most 2(m−1) edges in total, so at least 2 survive. ∎

(The construction follows the signed translates of [M, Defn 3.11]; GM Cor 5.3 instead uses unsigned translates and needs covering. Here the squares close only for usable labels; that is the new constraint.)

**Corollary 3.5 (parity choice).** In Lemma 3.4, suppose C has at least two distinct usable edges of one type and at least one usable edge of the other type. Then the number of type-1 terms can be made of either parity. If C has at least two distinct usable edges, all of type 1, the number is m − 1. (Sequences used: (e1, e2, e1, …) and (e0, e2, e1, e2, …).) ∎

## 4. Proof of Theorem B

Let S be irredundant and not tight. We find c ∈ S, z ∈ G' ∖ {e} and B = S ∖ {c} such that:

- **(Base)** B contains a, b with [a, b] ∉ {e, z}.
- **(Link)** some t ∈ B has [c, t] = z, and either
  - **(Even)** |G : ⟨B⟩G'| is even, or
  - **(Free)** some u ∈ B has [c, u] = e.

**Step 1: (Base) and (Link) give a Hamiltonian cycle.** Put N = ⟨z⟩ and K = ⟨B⟩N. By (Base), y = [a, b] ∈ K ∖ N, so K ⊇ G', and K is normal with G/K = ⟨cK⟩ cyclic. Let r = |G : K|. If r = 1, then ⟨B⟩G' = G, so ⟨B⟩ = G (Lemma 2.1(3)), contradicting irredundance. So r ≥ 2.

Let L = K/N. Then L' = G'/N has order 2 and L/L' = K/G'. B is irredundant in L and has distinct images in L/L' (Lemma 2.1(3'), with N = ⟨z⟩ and N = G').
- If |B| = 2, Lemma 3.1 gives a Hamiltonian cycle D in Cay(K/G'; B) with voltage generating L', using both labels.
- If |B| ≥ 3, the GM-consequence (§1) gives D, and D uses every label of B.

In both cases [M, Lem 2.8] makes C0 = D² a Hamiltonian cycle in Cay(L; B). Its voltage v0 = (ΠD)^2 = e. Every label of B occurs at least twice in C0, so C0 has at least two edges labelled t^{±1} (type 1). Under (Free) it also has an edge labelled u^{±1} (type 0).

Apply Lemma 3.4 with H = L, σ = c and m = r. The voltage is z^X, where X is the number of type-1 links.
- Under (Even), take all links of type 1 (Cor 3.5). Then X = r − 1, which is odd.
- Under (Free), choose X odd (Cor 3.5).

Either way, the result is a Hamiltonian cycle in Cay(Q; S) with voltage z, which generates N. By [M, Lem 2.8] it lifts to a Hamiltonian cycle in Cay(G; S).

**Step 2: (Base) and (Link) can always be met when S is not tight.**

*Observation.* If c ∈ S is not central, the values [c, s] for s ∈ S∖{c} generate a nontrivial subgroup of G'. All pairs from S together generate G' (Lemma 2.1(2)).

*Case I: some c ∈ S commutes with some u ∈ S∖{c}, and c is not central.* Fix such c and u. Consider the set Z_c = {[c, s] : s ∈ S∖{c}} ∖ {e}, which is nonempty.
- **(a) Z_c = {z} is a singleton.** Since the [s, s'] generate G' ≠ ⟨z⟩, some pair has commutator outside {e, z}. That pair does not involve c, so it lies in B. This gives (Base); (Link) and (Free) hold via t and u.
- **(b) Z_c ⊇ {z, z'} with z ≠ z'.** If B has a pair with commutator outside {e, z}, use z. Otherwise every pair in B has commutator in {e, z}.
  - If some pair in B has commutator z, use z' instead: that pair has commutator outside {e, z'}, and (Free) still holds via u.
  - Otherwise B is pairwise commuting. Then replace c by an element d ∈ B with [c, d] = z ≠ e as the outer element, so the new base is S ∖ {d}.
    - (Base) holds via the pair (c, t'), where [c, t'] = z' ∉ {e, z}. Here t' ≠ d.
    - (Link) holds via t = c.
    - (Free) holds via any s ∈ S∖{c, d}, which commutes with d. Such s exists because |S| ≥ 3.

*Case II: every non-central c ∈ S commutes with no other element of S.*
- If S had a central element s, any non-central c would commute with s. So S has no central element, and hence S is pairwise non-commuting (condition 1 of tightness).
- S is not tight, so some c ∈ S has P-parts of S∖{c} not generating P. By Lemma 2.1(5), (Even) holds for this c.
- Pick z ∈ Z_c.
  - If B has a pair with commutator outside {e, z}, we are done.
  - Otherwise all pairs in B have commutator z (none is e). Since the [s, s'] generate G', Z_c contains some z' ≠ z. Switch to z': every pair in B now has commutator z ∉ {e, z'}, giving (Base). (Link) holds via the t' with [c, t'] = z', and (Even) does not depend on z. Since |B| ≥ 2, such a pair exists.

Cases I and II cover every non-tight S, because G is nonabelian and so not every element is central. ∎

## 5. The tight case

Let S be tight. The construction then needs more than one outer level.
- Every element is P-inessential, so the last level always has odd index. Lemma 3.4 gives v_new = v^m · z^X with m odd.
- There are no commuting pairs, so every usable label has type 1.
- So the voltage changes only at a level with even index. This happens in particular when the new element's P-image leaves the span of the base so far.

**Proposition 5.1.** Let S be tight. Suppose there exist z ∈ G'∖{e} and a subset B ⊆ S such that:
1. B contains a pair with commutator ≠ z;
2. the P-images of B do not span V;
3. every s ∈ S∖B can be joined to B by a chain s = s_0, s_1, …, s_k ∈ B with [s_{i−1}, s_i] = z.

Then Cay(G; S) is Hamiltonian.

*Proof.* Take the base cycle on ⟨B⟩N/N as in Step 1, using Lemma 3.1 or the GM-consequence; its voltage is e. List S∖B in an order in which each element has a z-partner earlier in the list or in B; condition 3 gives such an order. Apply Lemma 3.4 once per element. Every link has type 1, so a level with index m sends v to v^m · z^{m−1}:
- if m is even, the result is z;
- if m is odd, v is unchanged.

Every level index satisfies m_j ≥ 2: by Lemma 2.1(3')(a), s_j ∉ ⟨S_{j−1}⟩N. So s_j^{±1} occurs at least twice in the cycle after its level (Lemma 3.4), and it can serve as a z-partner later.

By condition 2, some level enlarges the span of the P-images in V. That level has even index:
- every H_j contains Q', so m_j is the index of the images in G/G' = P/P' × A;
- the 2-part of m_j exceeds 1 when s_{j,P} leaves ⟨S_{j−1}⟩_P P';
- leaving the span in V implies this.

After that level v = z, and it stays z. Lift with [M, Lem 2.8]. ∎

**Lemma 5.2.** If S is tight, then the hypotheses of Proposition 5.1 hold for some z.

*Notation.* Fix z ∈ G'∖{e}. Let Γ_z be the graph on S with an edge {s, s'} whenever [s, s'] = z, and let C_1, …, C_k be its components. Identify each s with its image in V; these images are distinct and nonzero, since equal images commute and a zero image is central. Define φ_z := λ∘β, where λ: G' → F2 is the linear functional with kernel ⟨z⟩. It is an alternating bilinear form on V.In the tight case β(s, s') ≠ e, so s and s' are adjacent in Γ_z exactly when φ_z(s, s') = 0.

*Fact (anticommuting families).* Let c_1, …, c_k ∈ V with φ(c_i, c_j) = 1 for all i ≠ j, where φ is alternating. Then the only possible nontrivial linear relation is Σ_{i=1}^k c_i = 0, and only when k is odd.

*Proof of Fact.* Suppose Σ_{i∈I} c_i = 0 with I ≠ ∅. Pairing with c_j gives |I| − 1 ≡ 0 for j ∈ I, and |I| ≡ 0 for j ∉ I. So I = {1, …, k} and k is odd. ∎

In particular dim span(c_i) ≥ k − 1, so k ≤ d + 1.

*Proof of Lemma 5.2.*

**(i) Some choice of representatives c_i ∈ C_i spans a proper subspace.**
- If k ≥ 2, take U to be a hyperplane containing the c_i, and B = S ∩ U. Then:
  - B contains c_1 and c_2. They lie in different components, so [c_1, c_2] ≠ z. This is condition 1.
  - span(B) ⊆ U ≠ V. This is condition 2.
  - Every component meets B, so every s ∈ S∖B reaches B along a z-path inside its component. This is condition 3.
- If k = 1, take B = {a, b} with [a, b] ≠ z. Such a pair exists because the commutators generate G' ≠ ⟨z⟩. Its span has dimension 2 < d.

**(ii) Every choice of representatives spans V.** Representatives of distinct components are non-adjacent, so they form an anticommuting family for φ_z. By the Fact, k ∈ {d, d + 1}, and k ≥ 3.

Let s ∈ C_i, and write s = Σ_{j∈J} c_j. For every l ≠ i, s is not adjacent to c_l, so

  1 = φ_z(s, c_l) = |J| − [l ∈ J] (mod 2).

Since there are at least two indices l ≠ i, there are only two possibilities:
- J ⊇ {1, …, k}∖{i} and |J| is even, or
- J = {i}, that is, s = c_i.

*Case k = d + 1.* By the Fact, Σ c_j = 0 and k is odd. The first possibility gives J = {1, …, k}∖{i}, so s = Σ_{j≠i} c_j = c_i. So every component is a singleton, and no pair of S has commutator z.
- Every pair therefore has commutator in {z', z''} = G'∖{e, z}.
- A graph or its complement is connected, so Γ_{z'} or Γ_{z''} is connected, say Γ_{z'}.
- Both z' and z'' occur as commutators, because the commutators generate G'.
- So (i) applies to z' with k = 1.

*Case k = d.* The representatives form a basis.
- **If d is even,** the first possibility forces J = {1, …, d}, so s = Σ_j c_j. Then φ_z(s, c_i) = d − 1 = 1. So s is not adjacent to c_i, and C_i ⊆ {c_i, s} cannot be a connected component unless C_i = {c_i}. Hence S = {c_1, …, c_d} is a basis of V. Then every element is P-essential, which contradicts tightness.
- **If d is odd,** the first possibility gives s = c_i' := Σ_{j≠i} c_j. This vector is adjacent to c_i, since φ_z(c_i', c_i) = d − 1 = 0. S is not a basis (tightness), so some C_i = {c_i, c_i'}. Choosing c_i' as the representative of C_i gives representatives inside span(c_j : j ≠ i), a hyperplane. This contradicts (ii).

So (i) holds for some z. ∎

**Proof of Theorem A.** Let S be a connected generating set and S0 ⊆ S an irredundant generating subset.
- If S0 is not tight, Theorem B applies.
- If S0 is tight, Lemma 5.2 and Proposition 5.1 apply.

In both cases Cay(G; S0), and hence Cay(G; S), has a Hamiltonian cycle. ∎

## 6. What is used
- [M] Lem 2.6, Lem 2.8 (Factor Group Lemma), Lem 2.14; Defn 3.10 and Lem 3.12, re-derived as Lemma 3.3 for Q.
- [GM] Lem 2.5 and Prop 6.2. Covering is not needed: every label occurs, by irredundance. Used only when |B| ≥ 3; Lemma 3.1 replaces it when |B| = 2.
- Class-2 commutator calculus (Lemma 2.1) and Burnside's basis theorem.
- Not used: Witte's p-group theorem, Keating–Witte, Durnberger, or induction on |G|.

## Changelog
- **v2** (after recheck round 1, verdict PASS-WITH-FIXES):
  - **F1:** Lemma 2.1(3) is now restricted to H = G. The general form was false.
  - **F2:** added Lemma 2.1(3'): B is irredundant mod N and has distinct images mod G'. It is used in §4 Step 1 and in Prop 5.1.
  - **F3:** Prop 5.1 now states m_j ≥ 2 at every level, with the reason.
  - **F4:** Lemma 3.4 now states that the new label occurs 2(m−1) ≥ 2 times in C⁺.
  - **Nits:** F5 (why the span-enlarging level has even index), F6 (φ_z defined as λ∘β), F7 ("exactly when" → "in particular when"), F8 (ladder modelled on [M, Defn 3.11]).
  - **v3** (after recheck round 2, PASS-WITH-FIXES): R1 Lemma 3.4 assumes σ̃ ∉ H; R2 |P| ≥ 32 justified in Remark C, bound sharp; nits R3–R6.
  - **F9 closed (2026-12-13):** tight case run end to end in groups of order 2592 (162/162) and 7776 (54/54); TESTS.md §2b.
