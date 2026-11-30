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

## S5 — Induction using a cover by three coordinate-symbol pairs

A cover by three pairs `(coordinate, letter)` would give a factor-three
link induction toward `D = 3`, but such a cover need not exist. Take
`{000, 011, 101, 110}` and a disjoint-alphabet copy
`{222, 233, 323, 332}`. In each block every pair agrees in exactly one
coordinate, and every triple has a coordinate with exactly two equal
letters. A mixed triple is blocked where its two words from the same
block agree. The union is thus 3-free. Neither block can be covered by
one pair and no pair meets both blocks, so a cover needs at least four
pairs. Fixing both letters in the first coordinate of each block gives
a cover of size four. This does not preclude other induction arguments.

## S7 — General `D = 3` implies the three-petal sunflower conjecture

This is a one-way reduction, not an equivalence between the sharp base
and the existence of some constant. Let `F` be a 3-sunflower-free
`k`-uniform set family, with `k ≥ 1`. Colour the ground set independently
and uniformly with `k` colours. Each set is rainbow with probability
`k!/k^k`, so some colouring keeps at least that fraction of `F`. A rainbow
set is the word listing its element of each colour. Three such words
forming a sunflower would give three distinct sets whose pairwise
intersections are exactly the elements in the constant coordinates.
Thus the rainbow word family is 3-free.

If `D = 3` works for words, this gives
`f(k,3) ≤ floor(3^k k^k/k!) + 1`, whose right-hand side is asymptotic
to `(3e)^k / sqrt(2πk)`. The converse using an arbitrary set-space base
only gives an arbitrary word-space base via coordinate-symbol pairs.
[OpenAI's fixed-base theorem](LITERATURE.md#upper-bounds) already gives
existence of a base, including in words; it does not give `D = 3` or
the displayed quantitative bound. Thus the reduction explains what is
at stake but does not show the sharp question is out of reach.

There is a concrete obstruction to extending the small-width trace
count using a bound `I_j ≤ C·2^j` on intersecting families. Appending a
fixed letter makes any 3-free family intersecting without introducing
a sunflower. Applied to [products](RESULTS.md#products) of the 12-word
width-three witness, this gives `I_(3t+1) ≥ 12^t`, which beats
`C·2^(3t+1)` for every fixed `C` and large enough `t`. A trace argument
at base three would need to use compatibility between classes, not
just their individual maxima.

## S8 — Small-width local search plateaus in word and set space

Multithreaded local search with random perturbation and greedy completion
(independently checking every triple) plateaued at small widths without
beating the structured constructions:

- **Word space (`r = 3`):** at `n = 4, m = 6`, unrestricted search reached 27
  and intersecting search reached 13; at `n = 5, m = 6`, unrestricted search
  reached 72 and intersecting search reached 36 (the best product base here
  remains `72^(1/5) ≈ 2.3522`).
- **Uniform set space (`r = 3`):** intersecting 5-uniform search over ground
  sizes `v = 9, …, 16` reached 42, 48, 58, 66, 72, 78, 78, and 66,
  respectively (`78^(1/4) ≈ 2.9718` for substitution, below `√10 ≈ 3.1623`);
  unrestricted 4-uniform search over `v = 10, …, 13` reached 31, 36, 37, and
  40, short of the 54-member doubled Abbott–Hanson seed.

Unstructured local search at small widths faces dense local optima well below
the recursive substitution threshold. By contrast, lifting the recursive
Abbott–Hanson–Sauer set construction into words directly achieves base `√10`
and refutes `D = 3` ([S8](RESULTS.md#s8--set-to-word-lifting-refutes-d--3-and-gives-base-at-least-10)).

## Scope notes

[S1](RESULTS.md#s1--the-three-petal-spread-constant-must-be-at-least-four)
excludes `r ≤ 3` at `k = 3`. Excluding all `r ≤ 3` does not refute `R2.H2`,
which asks for some positive integer threshold.
