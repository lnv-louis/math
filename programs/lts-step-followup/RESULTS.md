# A073761: the proper period cannot have index two

[OEIS A073761](https://oeis.org/A073761) ·
[Left to Solve H2](https://lefttosolve.com/p/oeis-a073761.R1.H2) ·
[Lean definitions and reduction](https://github.com/lefttosolve2/open-math-agents/pull/103671)

Let `p` be prime and coprime to 10. Write `d = ord_p(10)`, with `10 | d`.
If the digits in the period of `1/p` are equally frequent, then
`d ≠ (p−1)/2`.

## Proof

Let `H = ⟨10⟩ ⊆ (ℤ/pℤ)×`, with representatives in `[1,p−1]`.
Since `d | p−1`, we have `p ≡ 1 (mod 10)`. Each long-division step
has the form `10r = pb + r′`, where `b` is the digit. Therefore
`b ≡ −r′ (mod 10)`. The next remainders `r′` run through `H`
once per period, so uniform digits make the representatives of `H`
uniform modulo 10 and hence modulo 5.

Suppose `d = (p−1)/2`. Then `H` is the quadratic-residue subgroup,
and its quadratic character `χ` is even: the subgroup has even order
and contains `−1`. The whole range `[1,p−1]` is uniform modulo 5,
as is its subset `H`. On each residue class modulo 5 the sum of
`χ(r) = 2·1_H(r) − 1` over that range is therefore zero.

Take an odd primitive Dirichlet character `ψ` modulo 5, for example
`ψ(2) = i`. The product `θ = χψ` is primitive modulo `5p`
(the conductors are coprime) and is odd. Consider the sum

$$
S = \sum_{n=0}^{5p-1} n\theta(n)
  = \sum_{r=1}^{p-1}\chi(r)\sum_{j=0}^4(r+jp)\psi(r+jp).
$$

In the inner sum the term multiplied by `r` vanishes, since
`r+jp` runs through all residues modulo 5 and `ψ` is nonprincipal.
The rest, `p∑ⱼ j ψ(r+jp)`, depends only on `r mod 5`. The five
vanishing quadratic character sums give `S = 0`. But
`L(0,θ) = −S/(5p)`, and the functional equation for the primitive odd
character `θ` relates this value by a nonzero factor to
`L(1,conj θ) ≠ 0`. This contradiction excludes index two.
The special-value formula follows from the
[Hurwitz zeta decomposition](https://dlmf.nist.gov/25.15.E3) and
[the value at zero](https://dlmf.nist.gov/25.11.E13); see also the
[primitive functional equation](https://dlmf.nist.gov/25.15.E5).

## What this does not prove

At index larger than two, uniformity of the subgroup does not give
vanishing sums for an individual nontrivial character on the quotient
group. Expanding the subgroup indicator yields a sum over several
characters; individual nonvanishing does not preclude cancellation.
This argument leaves every higher index open.

The exact Lean target requires `per p = p − 1` under the primality,
coprimality, divisibility, and `Equi p` hypotheses. It admits a reduction
into two independent hypotheses under those same assumptions:
`2 * per p ≠ p − 1` and
`2 * per p ≠ p − 1 → per p = p − 1` (equivalently, the conclusion
in the case outside index two). Applying the latter to the former
proves the original target. The first is the case proved here on paper;
the second is unproved.

The pinned Mathlib has `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`,
`DirichletCharacter.LFunction_eq_completed_div_gammaFactor`, and
`DirichletCharacter.LFunction_apply_one_ne_zero`. They provide a route
to the needed nonvanishing at zero, not a ready-made lemma. Mathlib's
`HurwitzZetaValues.lean` explicitly omits the needed value at zero
(its Bernoulli formula requires a strictly negative integer).
No ready-made generalized Bernoulli or weighted character-sum bridge
was found. The index-two proof is feasible in principle, not a short
formalization with the current library.
