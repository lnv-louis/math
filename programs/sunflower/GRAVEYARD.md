# Graveyard

## S2 — `σ > 4` from width-four or width-five seeds

Retired. The size condition of [`R2.H2`](https://lefttosolve.com/api/problems/Erdos20.erdos_20.R2.H2)
needs `r^m < |G|`, so `σ(G) ≤ |G|^(1/m)`. Write `g(m)` for the largest
3-sunflower-free `m`-uniform family. A maximal pairwise-disjoint subfamily
has at most two members, so at most `2m` points meet every member. The link
of each point is 3-sunflower-free and `(m−1)`-uniform. Hence
`g(m) ≤ 2m·g(m−1)`. With `g(4) ≤ 83` ([Axante et al.](https://arxiv.org/abs/2609.06175)),
`g(5) ≤ 830 < 4^5`, and `g(4) < 4^4`. Thus no width-four or width-five seed
has `σ > 4`. Disjoint products preserve `σ` ([S1](RESULTS.md#product-rule)),
so their products cannot either.

Still open: substitutions, as in the width-nine witness. These change `σ`,
but they would have to give a 3-sunflower-free family with more than `4^m`
members. The best growth rate in the [literature map](LITERATURE.md) is
`10^(1/2) ≈ 3.16`.

## Scope notes

[S1](RESULTS.md#s1--the-three-petal-spread-constant-must-be-at-least-four)
excludes `r ≤ 3` at `k = 3`. Excluding all `r ≤ 3` does not refute `R2.H2`,
which asks for some positive integer threshold.
