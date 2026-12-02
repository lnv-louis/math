# Herzog–Schönheim over an A5, SL(2,5) or A6 core: every quotient prime except 7

*Status:* paper proof plus exact computation. A non-author referee inside the project checked every step and recomputed every constant with its own code ([large-primes/referee/verdict.yaml](large-primes/referee/verdict.yaml): PASS). Not Lean. Author: Nguyen Vu Le, with Claude agents.

*Credit.* The method is Murali Menon's largest-prime argument for solvable groups ([Menon], §§2–5). Prop 5.1′ is his Prop 5.1 with one change: Sun's bound in G/F_p is weakened by the constant κ. The new parts are Lemma A1, Lemma K, the κ values and the induction. [Menon] is an unrefereed preprint; its author states that the proof is formalized in Lean 4.

## Statement

**Theorem L.** Let G be a finite group whose solvable residual F = G^(∞) is A5, SL(2,5) or A6, and suppose 7 does not divide |G|. Then every part of every coset partition of G with pairwise distinct indices contains F.

Hence:

- (i) no coset partition of G with trivial common core has distinct indices (unconditional);
- (ii) G is HS when [G : F] < 1440, by Margolis–Schnabel (all groups of order < 1440);
- (iii) G is HS for every [G : F], given Menon's theorem for solvable groups (arXiv 2611.11002, unrefereed).

Before this, the A5 and A6 cores needed every prime of |G/F| to be 2, 3 or 5 ([SHELL.md](SHELL.md) Theorem 6), or one of the finite cases in [MIXED.md](MIXED.md) and [SLICE.md](SLICE.md). Theorem L allows every prime ≥ 11. Examples: A5 × C11, A5 × C_{11·13}, S5 × (C11 ⋊ C5), A6 × C13.

**Corollary.** For the A5 core, let r₇ be the {2,3,5,7}-part of [G : F]. If r₇ ≤ 3000 and r₇ ≠ 2520, every part contains F (Theorem L's induction, with MIXED.md and SLICE.md at the prime 7).

What is open: quotients whose largest prime is 7 (see "Limits").

## Idea

Menon proves the solvable case at the largest prime p of |G|, with F_p = ⟨p-elements⟩. Two steps there use solvability: Sun's coset union bound in G/F_p, and a divisibility lemma on F_p (Menon Remark 7.1). For p ≥ 11 and our cores:

1. **F_p is solvable.** Aut(F) is a {2,3,5}-group, so p-elements centralise F.
2. **Sun's bound fails in G/F_p, but only by a constant factor.** Define κ(X) as the best constant in |⋃ x_jL_j| ≥ κ·|X|·dens(⋃ [X : L_j]ℤ). Sun: κ = 1 for solvable X. Lemma K: κ(L) ≥ κ(N)·κ(L/N). Exact search: κ(A5) = κ(SL(2,5)) = 7/8 and κ(A6) ≥ 7/8.
3. **Menon's count has room.** His constant satisfies c_pΠ ≤ 0.5882 for every p ≥ 11 (maximum at p = 13), below 7/8.

## Notation

Π_P = ∏_{q∈P} q/(q − 1). F_p = ⟨p-elements of G⟩. For a part g_iH_i and a normal subgroup N: h_i = [G : H_iN] and l_i = [N : H_i ∩ N]. "Menon x.y" is a result of [Menon], arXiv:2611.11002v1 (the only version as of 2 Dec 2026); "Sun" is Sun 2004, Theorem 3.1 with H = 1 (Menon Theorem 2.4).

## Proofs

### Lemma A1

Let F ∈ {A5, SL(2,5), A6} be normal in G with G/F solvable, and let p ≥ 7 be prime. Then F_p ≤ C_G(F), C_G(F) is solvable, and F ∩ F_p ≤ Z(F).

*Proof.* G/C_G(F) embeds in Aut(F), of order 120, 120 or 1440. These are {2,3,5}-numbers, so every p-element centralises F. C_G(F) ∩ F = Z(F) is abelian, and C_G(F)/Z(F) ≅ C_G(F)F/F ≤ G/F is solvable. □

So Menon 4.2 applies to F_p: it needs F_p solvable and the property of Menon 4.1, which holds in every finite group.

### Lemma K (the Sun constant is supermultiplicative)

For N ⊴ L, κ(L) ≥ κ(N)·κ(L/N). In particular κ(L) ≥ κ(N) when L/N is solvable.

κ(X) is the minimum over all nonempty finite families of left cosets, with repeated indices allowed and with families that need not cover X.

*Proof.*

1. Let x_jL_j be given, with l_j = [N : L_j ∩ N] and h_j = [L : L_jN]. Let X_j ⊆ L/N be the image of x_jL_j, a coset of index h_j.
2. If x_jL_j meets yN in y′, then x_jL_j ∩ yN = y′(L_j ∩ N). After left translation by y⁻¹, the pieces in yN are left cosets in N of indices l_j, one for each j with yN ∈ X_j.
3. By κ(N) in each N-coset: |⋃_j x_jL_j| ≥ κ(N)·|N|·Σ_{y∈L/N} dens(⋃_{j : y∈X_j} l_jℤ).
4. Let M be a common multiple of all l_j and h_j. Averaging over n ∈ ℤ/M: Σ_y dens(⋃_{j∋y} l_jℤ) = E_n |⋃_{j : l_j | n} X_j|.
5. By κ(L/N) for each family {X_j : l_j | n}, this is ≥ κ(L/N)·|L/N|·E_n dens_m(⋃_{j : l_j|n} h_jℤ) = κ(L/N)·|L/N|·dens_{(n,m)}(⋃_j l_jℤ × h_jℤ).
6. By Sun in the abelian group (ℤ/M)², where l_jℤ/M × h_jℤ/M has index l_jh_j: dens_{(n,m)}(⋃_j l_jℤ × h_jℤ) ≥ dens(⋃_j l_jh_jℤ).
7. Multiply. Empty fibres give 0 on both sides. □

### κ values (exact computation)

One coset per index of a divisibility antichain suffices: the divisibility-minimal indices fix dens, and dropping cosets only shrinks the union. The first coset is moved to a subgroup class representative by translation and conjugation; later cosets range over all cosets of all subgroups.

- κ(A5) = 7/8. Exactly 5 antichains fall below 1: (12,20,30) 7/8, (12,15,20) 9/10, (10,12,15) 11/12, (6,15,20) 13/14, (6,10,15) 15/16. Each loses exactly one element.
- Witness for 7/8: with |a| = 3, |b| = 2, |ab| = 5 in A5, the cosets ⟨a⟩, a⟨b⟩, ⟨ab⟩ (indices 20, 30, 12) have union 7, while 60·dens{12,20,30} = 8.
- κ(SL(2,5)) = κ(S5) = κ(A5 × C2) = 7/8, exact.
- κ(A6) ≥ 7/8: certified by a threshold search (pairwise Bonferroni bound for 104 of 108 antichains, exhaustive search for the other 4).

By Lemma K, κ(L) ≥ 7/8 for every L with a normal subgroup F̄ ∈ {A5, SL(2,5), A6} and L/F̄ solvable.

### Prop 5.1′ (Menon Prop 5.1 with a weak Sun bound)

Let p ≥ 5 be the largest prime divisor of |G|, N = F_p solvable, and κ(G/N) ≥ κ > 0. Let P be the primes ≤ p and c_p = 1/p + (1 − 1/p)·Σ_{q<p} q^{−ord_p(q)}. If c_pΠ_P < κ, every part of every distinct-index coset partition of G contains N.

*Proof.* Menon's proof of Prop 5.1, with two changes:

- Menon 4.2 is applied to F_p, which is solvable by hypothesis.
- Menon 3.2 is replaced by W(↑{v(h_i) : i ∈ I}) ≤ (Π/(κr))·|⋃_{i∈I} X_i|, which follows from κ(G/N) and Menon 2.5.

Then ν ≤ c_pW(U) ≤ (c_pΠ/κ)ν, so a non-universal part forces c_pΠ ≥ κ. Solvability enters Menon's proof only through Menon 2.4 on G/N and Menon 4.2 on N (Menon Remark 7.1), and Prop 5.1 uses no minimality. □

### Lemma 5.2′

c_pΠ < 7/8 for every prime p ≥ 11.

*Proof.* Exact fractions for 11 ≤ p ≤ 300; the maximum is 0.58816 at p = 13, then 0.4612 at p = 11. For p ≥ 256, Menon 5.2 gives (c_pΠ)³ < 1/2, so c_pΠ < 0.7938. □

At p = 5 and p = 7 the values are 0.9745 and 1.0991, above 7/8.

### Proof of Theorem L

Induction on |G| within the class of groups with core in {A5, SL(2,5), A6} and order prime to 7.

1. If |G| is {2,3,5}-smooth, use SHELL.md Theorem 6 (Lean: `K235.k235`): all three cores satisfy its class condition (*).
2. Otherwise the largest prime p of |G| is ≥ 11. Put N = F_p ≠ 1. By Lemma A1, N is solvable, and G/N has the normal subgroup F̄ = FN/N ≅ F/(F ∩ N) with solvable quotient. By Lemma K, κ(G/N) ≥ 7/8 > c_pΠ. By Prop 5.1′ every part contains N.
3. The partition descends to G/N with the same distinct indices. G/N is in the class: its core is F̄, which is F, or A5 when F = SL(2,5) and Z(F) ≤ N; and 7 ∤ |G/N|.
4. By induction every H_i/N contains F̄, so H_i ⊇ FN ⊇ F. □

(i)–(iii) follow as in SHELL.md corollaries (i)–(iii). Menon's main theorem is used only in (iii).

## Dependencies

- Sun 2004, Theorem 3.1 with H = 1 (published).
- Menon 2.5, 4.1, 4.2 and the Prop 5.1 count. These are short lemmas with full proofs in the preprint; the referee re-read them. The preprint is unrefereed.
- Menon 5.2 for p ≥ 256 (the referee rechecked its inputs).
- SHELL.md Theorem 6 (Lean-checked).
- Margolis–Schnabel Theorem A for (ii).
- The κ computations (Python, two independent implementations; not formalised).

## Checks

| Check | Author | Referee |
|---|---|---|
| κ(A5) = 7/8, 5 antichains below 1 | `author/kappa.py` | `referee/kappa_ref.py` (exact) |
| κ(SL(2,5)) = κ(S5) = 7/8 | `author/kappa2.py` | `referee/kappa_ref.py` |
| κ(A6) ≥ 7/8 | `author/kappa_a6.py` | `referee/kappa_ref.py` (thresh) |
| c_pΠ < 7/8 for p ≥ 11 | `author/cp.py` | `referee/cp_ref.py` (also Menon (8) inputs) |
| Lemma K step 6, 20000 random families, min ratio 1 | `author/test_k6.py` | read |
| Weak Sun, random and hill-climbed families | `author/weaksun.g` | `referee/weaksun_ref.g`: about 107k families on A5×C11, SL(2,5)×C11, S5×C11, A5×(C11⋊C5); 0 below 7/8 |
| Prop 5.1′ chain on random partitions with J ≠ ∅ | `author/chain.g` (650 partitions) | proof re-read |

Negative controls: S4 gives κ = 1; the referee's threshold mode finds the failing A5 family at τ = 89/100.

Distinct-index partitions do not exist at the testable orders, so the tests check the inequalities, not the conclusion.

## Limits

- The prime 7 is open. Menon §6 handles p = 7 with a margin that needs κ > 0.988; the cores give 7/8. Inserting one global constant into Menon §6 cannot work (author's computation); a fibre-specific bound might.
- κ(A6) ≥ 7/8 rests on an unformalised search. Theorem L needs only κ > 0.5882.
- Only these three cores. The method needs Aut(F) to be a {2,3,5}-group, κ(F) > max_{p ≥ 11} c_pΠ, and a base case for {2,3,5}-smooth orders.

## Reproduce

From `large-primes/referee/` (GAP 4 and Python 3, standard library):

```sh
gap -q -b export.g             # writes A5.dat, S4.dat, S5.dat, SL25.dat, A6.dat (about 2 s)
python3 -B kappa_ref.py A5 exact      # RESULT A5 kappa = 7/8
python3 -B kappa_ref.py SL25 exact
python3 -B kappa_ref.py A6 thresh 7 8
python3 -B cp_ref.py
```

## References

- [HS] M. Herzog and J. Schönheim, Research problem no. 9, Canad. Math. Bull. 17 (1974), 150.
- [Menon] M. Menon, The Herzog–Schönheim conjecture for solvable groups, preprint (unrefereed), arXiv:2611.11002v1, 7 Nov 2026. [arXiv:2611.11002](https://arxiv.org/abs/2611.11002). Lean source: github.com/Jostamon/erdos274-hs-solvable.
- [Sun] Z.-W. Sun, On the Herzog–Schönheim conjecture for uniform covers of groups, J. Algebra 273 (2004), 153–175. [arXiv:math/0306099](https://arxiv.org/abs/math/0306099)
- [MS] L. Margolis and O. Schnabel, The Herzog–Schönheim conjecture for small groups and harmonic subgroups, Beitr. Algebra Geom. 60 (2019), 399–418. [arXiv:1803.03569](https://arxiv.org/abs/1803.03569)
