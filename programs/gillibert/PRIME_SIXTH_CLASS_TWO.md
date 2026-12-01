# G25 — Rank-two drift lifts and class two through order `p⁷`

**Theorem.** Let `p` be an odd prime and `G` a finite `p`-group of
nilpotency class at most two. Suppose that for every subgroup `K ≤ G`
and proper subgroup `H < K` with `K = ⟨H,c⟩`, the relative defect
`W = K'/(K' ∩ H)` is either cyclic or isomorphic to `C_p²`. Then for
every connected undirected Cayley graph `Cay(G,S)` and every ordering
of its colors, there is a prefix-saturating Hamiltonian path. In
particular, `Cay(G,S)` has a fair traversal.

**Corollaries.** For every odd prime `p`, every connected undirected
Cayley graph has a fair traversal on:

1. Every class-at-most-two group of order `p⁶` (including the free
   class-two exponent-`p` group on three generators, where `G' ≅ C_p³`).
2. Every class-at-most-two group of arbitrary order `pⁿ` with
   `|G'| ≤ p²`.
3. Every class-at-most-two group of order `p⁷` (adding the single
   rank-three elementary abelian defect `q = p`, `H ≅ W ≅ C_p³`).

This resolves the open class-two order-`p⁶` case noted in
[G21](CLASS_TWO.md#what-stops-the-fixed-displacement-argument) and
[paper/pgroups.tex](paper/pgroups.tex), where the inside subgroup can
be Heisenberg (`H_p`) rather than elementary abelian `C_p²`.

## From Property (E) to a basis pair

Recall from [G21](CLASS_TWO.md#the-endpoint-condition-propagates) that
a profile `π` on `H` has **Property (E)** if for every nonzero
homomorphism `λ : H → F_p`, some `δ ∈ Δ(π)` satisfies `λ(δ) ≠ 0`.

Suppose `G = ⟨H,c⟩` has class at most two, `H < G`, `D = G'`,
`W = D/(D ∩ H) ≅ F_p²`, and `q = [G : HD] = pᵃ` (`a ≥ 1`). In the
quotient by `D ∩ H`, the commutator map `B : H → W` is surjective.

**Lemma (Basis pair).** If `π` has Property (E) on `H`, then there is
a basis `(e₁, e₂)` of `W ≅ F_p²` and elements `δ₁, δ₂ ∈ Δ(π)` such
that `B(δ₁) = e₂ + e₁` and `B(δ₂) = e₂ − e₁`.

*Proof.* Property (E) prevents `B(Δ(π))` from lying in a
one-dimensional subspace of `W`: any nonzero functional vanishing on
that line pulls back through `B` to a nonzero homomorphism `H → F_p`.
Hence `B(Δ(π))` contains two linearly independent vectors `w₁ = B(δ₁)`
and `w₂ = B(δ₂)`. Since `p` is odd, setting `e₂ = 2⁻¹(w₁ + w₂)` and
`e₁ = 2⁻¹(w₁ − w₂)` gives a basis of `W` with `e₂ + e₁ = w₁` and
`e₂ − e₁ = w₂`. Reversing the inside paths gives `δ₁⁻¹, δ₂⁻¹ ∈ Δ(π)`
with `B`-images `−e₂ − e₁` and `−e₂ + e₁`. ∎

Consequently, for any choice of join sign `η ∈ {1, −1}` and drift sign
`σ ∈ {1, −1}`, there is an inside path of profile `π` with
`B(δ) = σ e₁ + η e₂`.

## Generalized coarse cycle for arbitrary `q = pᵃ`

Write `w₀ = t₁ e₁ + t₂ e₂` in the basis `(e₁, e₂)` and use G21's
coset coordinates `(i, z₁, z₂)` subject to
`(i + q, z₁ − t₁, z₂ − t₂) ~ (i, z₁, z₂)`.

In the coarse coordinates `(i, z₂)`, every transition has `d₂ = η`,
independent of `σ`. In adjusted coordinates `(i, f₂)` with
`f₂ = z₂ + binom(i+1,2)`, the transitions act as the translations
`X = (1, 0)` and `Y = (−1, −1)` on
`K₂ = (ℤ × F_p) / ⟨(q, −t₂)⟩`, of order `L = qp`.

- If `t₂ ≠ 0` in `F_p`, then `X` generates `K₂` and `X^(qp)` is a
  closed directed Hamiltonian cycle of length `L = qp` with total
  phase shift `I_L = qp = p · q`.
- If `t₂ = 0`, then `K₂ ≅ ℤ/qℤ × F_p`. The naive `p`-round formula
  `p(q − 1)X + pY` fails to close when `q ≥ p²` (its phase is
  `−2p ≢ 0 (mod p²)`). Instead, the word `(X^(p−1) Y)^q` of length
  `L = qp` is a closed directed Hamiltonian cycle: at step `mp + r`
  (`0 ≤ m < q`, `0 ≤ r < p`) it visits `(m(p − 2) + r mod q, −m mod p)`.
  Bijectivity follows because `p | q` determines `r` modulo `p` and
  `gcd(p − 2, q) = 1` determines `m` modulo `q`. Its total phase shift
  is `I_L = q(p − 2) = (p − 2) · q`.

In both cases `I_L = c_q · q` is a multiple of `q` (hence of `p`), and
each residue of the phase `I_{k−1} mod p` occurs exactly `q ≥ p` times
along the cycle.

## Rank-two drift lift and propagation of Property (E)

Repeat the closed coarse cycle `p` times, using the same sequence of
signs `σ₁, …, σ_L ∈ {1, −1}` in every repeat. Put
`V_m = ∑_{k=1}^m σ_k ∈ F_p`. If `V_L = ∑_{k=1}^L σ_k = 0` in `F_p`,
then `v₁` returns to `0` at the end of every repeat, and reducing the
phase by `c_q · q` shifts `z₁` by the constant

```text
Γ = c_q t₁ − ∑_{m=1}^L η_m V_m = c_q t₁ + ∑_{k=1}^L I_{k−1} σ_k   (in F_p),
```

where the second equality is summation by parts using `∑_{m=1}^L η_m = 0`
in `F_p`. At step `ℓ` of repeat `r` (`0 ≤ r < p`), the coarse coset
`(i, z₂)` is independent of `r`, while `z₁(r, ℓ) = z₁(0, ℓ) + r Γ`.
Thus if `Γ ≠ 0`, all `p L = q p²` cosets are visited once.

To ensure `∑ σ_k = 0` and `Γ ≠ 0` in `F_p`: start with `σ_k = 1` for
all `k` (so `∑ σ_k = L = qp ≡ 0 (mod p)`). If `Γ = 0`, pick `p − 1`
indices with `I_{k−1} ≡ 0 (mod p)` and one index with
`I_{k−1} ≡ 1 (mod p)` (possible since every residue appears `q ≥ p`
times), and flip those `p` signs from `1` to `−1`. This changes
`∑ σ_k` by `−2p ≡ 0 (mod p)` and changes `Γ` from `0` to `−2 ≠ 0`
(since `p` is odd).

Omit the final join `η_L`. Because `p | I_L`, the `c`-exponent of the
last start is `p I_L − η_L ≡ −η_L ∈ {1, −1}`, which is nonzero modulo
`p`. By the same last-block argument as in G21, **Property (E) is
preserved** after every rank-two elementary abelian enlargement.

## Proof of the corollaries

For any enlargement `H < K = ⟨H,c⟩ ≤ G` in a class-two `p`-group,
`|K| = q |H| |W|` with `q ≥ p` and `|H| ≥ |W|` (surjectivity of `B`).

1. **Order `p⁶`:** `|W|² ≤ |H||W| = |K|/q ≤ p⁵`, so `|W| ≤ p²`. Every
   defect `W` is cyclic or `C_p²`.
2. **`|G'| ≤ p²`:** every relative defect `W` is a subquotient of `G'`,
   so `|W| ≤ p²`, hence cyclic or `C_p²`.
3. **Order `p⁷`:** if `W` has exponent at least `p²`, then `q W = 0`
   forces `q ≥ p²`, and noncyclic `W` has `|W| ≥ p³`, giving
   `|K| ≥ p² · p³ · p³ = p⁸ > p⁷`. Hence any noncyclic `W` is
   elementary abelian. Since `|W|² ≤ |K|/q ≤ p⁶`, either `W ≅ C_p²`
   (handled above) or `|W| = p³`, which forces equality `K = G`,
   `q = p`, `H ≅ W ≅ C_p³`, and `B` an isomorphism. In the final
   enlargement `H ≅ C_p³`, the prefix-saturating path of `H` uses `p²`
   free-sign `a₁`-lines, `p` free-sign `a₂`-blocks, and `p − 1`
   same-sign `a₃`-joins, so
   `B(Δ(π)) ⊇ {u₁ e₁ + u₂ e₂ + s e₃ : u₁, u₂ ∈ F_p, s ∈ {1, −1}}`.
   Repeating the length-`p²` coarse cycle in `(i, z₃)` `p²` times and
   steering `(z₁, z₂)` to `(j₁, j₂)` in repeat `(j₁, j₂) ∈ F_p²`
   visits all `p⁴` cosets.

## Where the current method stops

- **`p = 2` at order `64`:** oddness of `p` is used for `2⁻¹`, for
  `gcd(p − 2, q) = 1`, for `−2 ≠ 0`, and for the undirected color-size
  bound in the prefix criterion. Order 64 lies above the G13 census
  (order 47) and remains open.
- **Order `p⁸` and beyond:** at order `p⁸` a non-elementary-abelian
  defect `W ≅ C_{p²} × C_p` (`q = p²`, `|H| = |W| = p³`) can first
  occur, and at higher orders elementary defects `C_pʳ` with `r ≥ 3`
  over nonabelian `H` can occur without the full steering set of
  `H ≅ C_p³`.

## Verification

- Lean (`PrimeSixthClassTwo.lean`, checked with
  `lake env lean -DwarningAsError=true`): proves
  `exists_basis_pair_of_spanning`, `coarseCycle_bijective`,
  `naive_p2_nonclosure`, `drift_sum_by_parts`,
  `exists_nonzero_drift_signs`, `drift_bijective`,
  `final_phase_ne_zero`, and the exponent bounds `defect_bound_p6`,
  `defect_bound_p7`, and `non_elem_defect_lower_bound`.
- Python (`test_prime_sixth_class_two.py`, run via
  `python3 -m unittest discover -s .`): verifies full order-`p⁶`
  prefix-saturating Hamiltonian paths in the free class-two
  exponent-`p` group on three generators at `p = 3` (729 vertices) and
  `p = 5` (15625 vertices), general `q ∈ {p, p²}` rank-two drift lifts
  with all twists at `p = 3, 5, 7`, the `q = p²` non-closure
  obstruction, and the order-`p⁷` rank-three lift at `p = 3, 5`.
