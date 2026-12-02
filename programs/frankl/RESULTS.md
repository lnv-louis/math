# Frankl program results

## F1 — Why one fixed union partner is not enough

For an element `i` of a union-closed family `F`, write `F−` for the rows
avoiding `i` and `F+` for those containing it. If some `S ∈ F+` makes
`X ↦ X ∪ S` injective on `F−`, union closure puts every image in `F+`.
Thus `|F−| ≤ |F+|`, which is the desired half bound for `i`.

### Proof of the obstruction

Work on the five points 0 through 4. Let `C` consist of the empty set, the
five singletons, and the edges of the cycle `0–1–3–4–2–0`. Let `F`
consist of their complements. Intersections of distinct cycle edges have
size at most one, so `C` is intersection-closed and `F` is union-closed.
The rows in `F` have sizes three, four, and five. They separate the five
points because complements of singletons distinguish every pair. Each
point is absent from exactly three rows, corresponding to its singleton
and its two incident edges. Hence each occurs eight times among the eleven
rows; this is an obstruction to the method, not to Frankl's conjecture.

For any `S ∈ F+`, let `T` be its complement, so `i ∉ T`. In complements,
union with `S` becomes intersection with `T`. The two neighbors of `i`
are not adjacent in the cycle, so no row `T ∈ C` can contain both. If `j`
is the missing neighbor, the two distinct members `{i}` and `{i,j}` both
intersect `T` in the empty set. Their complements are the required collision.
The same argument applies to cycles of every length at least five.

More generally, when all rows of `C` have size at most two and `{i} ∈ C`,
intersection with a set `T` avoiding `i` is injective on the rows of `C`
containing `i` **if and only if** `T` contains every `j ≠ i` for which
`{i,j} ∈ C`. Necessity is the same collision. For sufficiency, the
intersection retains every element other than `i` of each row in the
fiber, so adjoining `i` recovers the original row.

The witness also has no transposition preserving the family (checked in
Lean), so no block partition with fewer than five blocks gives full within-block
permutation invariance.

### Checks and limits

- [FixedRow.lean](FixedRow.lean) proves the sufficient pairing rule and the
  complement characterization, and kernel-checks the five-point witness
  and its collisions using `decide`. The broader cycle argument above
  is a plain-math argument, not a separate Lean theorem.
- [search_fixed_row.py](search_fixed_row.py) exhausts labeled families on
  `n = 1,…,5` with full support, separation, and no members of size one or
  two. This is exhaustive in that range because a full-support union-closed
  family contains the full set and the script tries every permitted selection
  of its other rows. The search found 8,498 eligible families on five points;
  156 had no fixed-row injection, all with a triple and more than ten rows.
  The first witness is smallest by row count within the census, not a claim
  of minimality without those restrictions.
- With bit `i` representing point `i`, the same witness admits the inclusion
  matching `26 → 27, 28 → 29, 30 → 31` at point 0. So requiring matching
  instead of a single union partner is a genuinely different attack.

From the repository root, run:

```sh
python3 programs/frankl/search_fixed_row.py
proof="$PWD/programs/frankl/FixedRow.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

The Lean command uses a Mathlib-enabled Lake workspace, tested with Lean
4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

## F2 — Hall obstruction for inclusion matching

Let `F` consist of all nonempty unions of edges of a cycle of length at
least five. This family is union-closed. A nonempty vertex set belongs to
`F` exactly when it induces no isolated vertices: each vertex must belong
to an edge of the induced graph, and the union of those edges gives the set.

Fix a point `i`, let `a,b` be its neighbors, and delete `i,a,b` to leave
a path with vertex set `R` of size at least two. Both neighbors attach to
the path. The four rows `R ∪ S` for `S ⊆ {a,b}` avoid `i`. A containing
row is adjacent to one of these four exactly when it contains `R`, since
`R` is itself one of the four. It must also include at least one neighbor
of `i`; otherwise `i` is isolated. Thus the neighborhood consists of the
three rows `R ∪ {i} ∪ S` with nonempty `S ⊆ {a,b}`. By Hall's theorem no
matching saturates the avoiding fiber. This holds at every point, and
adjoining an empty row does not change the certificate.

On the cycle `0–3–2–1–4–0` the family has 16 rows, and each point occurs in
10. [Matching.lean](Matching.lean) kernel-checks union closure, these counts,
and the four-to-three Hall certificates for all five points by `decide`.
The general cycle proof above is not a Lean theorem. This refutes the
matching criterion, not Frankl's conjecture, and no novelty is claimed.

### Census and maximum-frequency variant

[search_matching.py](search_matching.py) exhausts the labeled union-closed
families on at most five points. Among families with nonempty support it
finds no obstructions below five points and 24 among 2,771,102 families on
five points: the 12 labeled cycles, each with or without the empty row.
The minimum of the best matching size minus avoiding-fiber size is −1 on
five points. The F1 witness saturates all five avoiding fibers. A seeded
search of 50,000 generator samples each on six and seven points gives zero
and one F2 obstructions, respectively; samples can repeat families.

The five-point census has 2,124 families with no saturating matching at a
maximum-frequency point, including the 24 F2 obstructions. For a failure
of only the maximum-frequency variant, write rows as bitmasks, with bit
`i` indicating point `i`. In the union-closed family
`(6, 9, 13, 14, 15, 17, 19, 22, 23, 25, 27, 29, 30, 31)`, point 0 is
the unique maximum (10 occurrences); the avoiding rows `6, 14, 22, 30`
have only `15, 23, 31` as containing supersets. Point 3 occurs nine times
and has the saturating matching `6 → 14, 17 → 25, 19 → 27, 22 → 30, 23 → 31`.

From the repository root, run:

```sh
python3 programs/frankl/search_matching.py
proof="$PWD/programs/frankl/Matching.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

## F3 — Obstructions to global-coupling gain substitution

In [Jiang (2609.08291)](https://arxiv.org/abs/2609.08291), the global
inverse-multiplicity coupling `P_*(A, B) = a(A) a(B) / r(A ∪ B)` (with uniform
input marginals `1/N`) has union law `ν_*` satisfying
`H(ν_*) − H(ν₀) ≥ V / (16 ln N) > 0`, where `ν₀(S) = r(S) / N²` is the
independent union law and `V` is the variance of the double-centered matrix
`R_{AB} = c_{AB} − c̄_A − c̄_B + c̄` with `c_{AB} = ln r(A ∪ B)`. Combining this
with the coordinatewise mixture `w₀ H(ν₀) + w₄ H(Z₄) ≥ ((1 − p) / m) ln N` via
`H(ν_*) ≤ ln N` yields `p ≥ c₀ + k₀ V / (16 ln² N)`.

### Three obstructions

1. **Dominance by the independent union entropy gap.** For any distribution `ν`
   supported on `F`, Gibbs' inequality gives `H(ν) ≤ ln N`, hence
   `H(ν) − H(ν₀) ≤ ln N − H(ν₀)`. In the mixture substitution, `P_*` never
   enters the lower bound, so any frequency gain from `H(ν_*) − H(ν₀)` is
   strictly dominated by directly lower-bounding `ln N − H(ν₀) = D(ν₀ ‖ Unif(F))`.
2. **Chains defeat any unconditional constant-fraction gain.** Let `C_N` be the
   chain `{∅, {0}, {0,1}, …, {0,…,N−2}}` of size `N ≥ 1`. Its union
   multiplicities are `r(A_k) = 2k + 1` for `k = 0, …, N − 1`, which sum to
   `N²`. Since `2k + 1 < 2N` for every `k < N`,
   `ln N − H(ν₀(C_N)) = ∑_k ((2k+1)/N²) ln((2k+1)/N) < ln 2`
   (asymptotically `ln 2 − 1/2 ≈ 0.19315`). Therefore, for every coupling `ν` on
   `C_N` (`N ≥ 2`), `(H(ν) − H(ν₀)) / ln N < ln 2 / ln N → 0`.
3. **Boolean cubes defeat Jiang's `V / (16 ln² N)` boost even at `p = 1/2`.**
   On `P(Fin n)` (`N = 2^n`, every element has frequency `1/2`), each `S` has
   `r(S) = 3^|S|`. Writing `s_i(A) = 1/2` if `i ∈ A` and `−1/2` otherwise,
   `|A ∪ B| = ∑_i (3/4 + (1/2) s_i(A) + (1/2) s_i(B) − s_i(A) s_i(B))`, so
   `R_{AB} = −(∑_i s_i(A) s_i(B)) ln 3`. By orthogonality of the centered bit
   indicators under coordinate toggling `A ↦ A ∆ {i}`,
   `V(P(Fin n)) = (n / 16) (ln 3)²`.
   Consequently, `V / (16 ln² N) = (ln 3)² / (256 n ln² 2) = O(1/n) → 0`, even
   though `p = 1/2` is constant and the true normalized global-coupling gain
   `(H(ν_*) − H(ν₀)) / ln N = (h((3 − √3)/4) − h(1/4)) / ln 2 ≈ 0.08980` is
   constant (and `ln N − H(ν₀) = n (ln 2 − h(1/4)) ≈ 0.18872 ln N`). More
   generally, on any `k`-fold product `F₀^k`, `V` scales linearly with `k` while
   `ln² N` scales as `k²`.

### Exhaustive census and low-frequency hybrids

[search_global_coupling.py](search_global_coupling.py) computes `ν₀`, `ν_*`
(via symmetric Sinkhorn scaling), `V`, and both ratios across structured
families, all 4,943 labeled union-closed families with `N ≥ 2` on `n = 4`, and
a seeded sample on `n = 5, 6, 7`:

- On all 4,943 families for `n = 4`, `H(ν₀) < H(ν_*) < ln N` holds strictly.
  The minimum of `gain / ln N` overall is `0.04350` (and minimum `gain / gap`
  is `0.37783`), both at `N = 6, p = 5/6` (`[15, 11, 7, 3, 1, 0]`). Among
  `p ≤ 1/2` families on `n = 4`, all attain `gain / ln N = 0.08980` and
  `gap / ln N = 0.18872` (Boolean cubes).
- Adjoining a chain `C_K` above `P([n])` with `K = α 2^n` fixes
  `p = (1/2 + α) / (1 + α) ∈ [1/2, 1)` and yields
  `(ln N − H(ν₀)) / ln N → 4(1 − p)² (1 − h(1/4) / ln 2)` as `n → ∞`, placing
  an explicit upper envelope on any frequency-dependent independent-gap bound.

[GlobalCoupling.lean](GlobalCoupling.lean) proves `shannonEntropy_le_log_card`,
`global_gain_le_indep_gap`, `chainFamily_union_closed`, `chainFamily_unionMult`,
`chainFamily_entropy_gap_lt_log_two`, `chainFamily_normalized_gain_lt`,
`powerset_freq`, `powerset_unionMult`, `powerset_doubleCenteredVar`, and
`powerset_jiang_boost` for general `N` and `n`, with axiom footprint
`[propext, Classical.choice, Quot.sound]`.

From the repository root, run:

```sh
python3 programs/frankl/search_global_coupling.py
proof="$PWD/programs/frankl/GlobalCoupling.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

## F4 — An independent entropy gap from size moments

Let `F` be a finite union-closed family with `N = |F| > 1`. Take independent
uniform rows `X,Y`, put `Z = X ∪ Y`, write `p_i = Pr(i ∈ X)`,
`p = max_i p_i`, and `μ = E|X|`. All logarithms are natural.

### A one-point moment criterion

For every `t ≥ 0`, Gibbs' inequality against the tilted law proportional to
`exp(t|A|)` on `F` gives

```text
ln N − H(Z) ≥ t E|Z| − ln E exp(t|X|)
            ≥ t (2 − p) μ − ln E exp(t|X|).
```

For the second inequality, independence gives
`E|Z| = Σ_i (2p_i − p_i²) ≥ (2 − p)Σ_i p_i = (2 − p)μ`.
Set `t = ln(3/2)`. Under the additional moment condition
`ln E (3/2)^|X| ≤ μ/2` and `p ≤ 1/2`, Reimer's average-size theorem gives
`μ ≥ ln N/(2 ln 2)`, so

```text
(ln N − H(Z)) / ln N ≥ ((3/2)ln(3/2) − 1/2) / (2 ln 2) ≈ 0.078048.
```

On this moment class, keeping `p` in the estimate gives a frequency bound.
Write `φ = (√5 − 1)/2` and `L = 2 ln 2`. The independent entropy bound in
[Chase–Lovett](https://arxiv.org/html/2211.11689), applied to two copies of
the uniform law, is `H(Z) ≥ (1−p) ln N / φ`. Combining the bounds for
`p ≤ 1/2` gives `(1−p)/φ ≤ 1 − (t(2−p) − 1/2)/L`, or
`p ≥ 1 − [1 − (t−1/2)/L] / [1/φ + t/L] ≈ 0.440888`. The same
frequency conclusion is immediate if `p > 1/2`. This is conditional, not
a new unconditional bound.

Boolean cubes satisfy the moment hypothesis: `ln E (3/2)^|X| = n ln(5/4)
≤ n/4 = μ/2`. Upper-cylinder bounds
`Pr(I ⊆ X) ≤ ∏_{i∈I} p_i` for every `I` also imply it by expanding
`∏_i (1 + 1_{i∈X}/2)`. But full upper-cylinder control is too strong on
this regime: applying it to the entire support of size `m` gives
`1/N ≤ ∏_i p_i ≤ 2^(-m)` since the top belongs to `F`. Together with
`N ≤ 2^m`, this forces the full cube when `p ≤ 1/2`. The criterion only
asks for one aggregate moment, not all cylinder bounds.

### Why optimizing the unweighted tilt is insufficient

Write `B_F(t) = t E|Z| − ln E exp(t|X|)`. Two controls separate the true
gap from what `sup_{t ≥ 0} B_F(t)` can certify:

1. **At exactly half, with repeated occurrence profiles.** Replace one
   coordinate of the `n`-cube by a block of `M = n²` identical coordinates.
   This is a union-preserving bijection; `p = 1/2` and the true gap remains
   `n (ln 2 − h(3/4))`, where `h` is binary entropy in nats. Now
   `|X| = M B + W`, where `B` is a fair bit and `W` independently counts
   the other `n−1` fair bits. Jensen gives
   `B_F(t) ≤ t(M+n−1)/4`. The contribution from `B=1` alone and Jensen
   on `W` also give `B_F(t) ≤ ln 2 − t(M−n+1)/4`. Thus every positive
   score is at most `ln 2 · (M+n−1)/(M−n+1) = O(1)`.
2. **Just above half, with distinct occurrence profiles.** Use the cube
   on `[n]` and adjoin `k=n²` rows `[n] ∪ {n+1,…,n+j}`, for
   `1 ≤ j ≤ k`. Unions involving a tail row yield the later row, so this
   is union-closed. Cube coordinates differ on the cube, and the tail
   coordinates have distinct nested occurrence profiles. The max
   frequency is `(2^(n−1)+k)/(2^n+k) → 1/2` from above. Put
   `η = E|Z|` and `s=n+k`. Jensen and the top row of mass `1/N` give
   `B_F(t) ≤ min(t(η−μ), ln N−t(s−η))`; the maximum of these intersecting
   bounds is `ln N (η−μ)/(s−μ)`. The uniform tail has probability `k/N`
   and the union tail has probability `1−(2^n/N)² ≤ 2k/N`. Each tail
   row has size at most `s`, so `μ = n/2 + o(1)` and
   `η = 3n/4 + o(1)`. The certificate bound tends to `ln 2/4`.
   Meanwhile, conditioned on staying in the cube, `Z` has independent
   `Bernoulli(3/4)` bits. The tail contributes at most
   `[1−(2^n/N)²] ln k` plus the entropy of the cube/tail indicator.
   Hence the true normalized gap tends to `1−h(3/4)/ln 2 ≈ 0.188722`.

These obstructions target the **certificate**, not the true gap.
The second does not rule out an unweighted tilt theorem for separating
families at or below half frequency. A weighted tilt can suppress the
bad coordinates in both examples; obtaining a weighted certificate for
arbitrary exact low-frequency families remains open.

[EntropyGap.lean](EntropyGap.lean) checks the finite Gibbs bound,
`mean_unionSize`, `gap_ge_size_tilt`, and
`normalized_gap_of_size_moment` with the Reimer inequality provided as a
hypothesis. Its final axiom footprint is
`[propext, Classical.choice, Quot.sound]`. The examples and the
Chase–Lovett application above are plain-math results.

```sh
python3 programs/frankl/check_entropy_gap.py
proof="$PWD/programs/frankl/EntropyGap.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

### F4 — Fiber-corrected trace tests

Let `S` be a set of retained coordinates, `T(A) = A ∩ S`, and
`C(B) = #{A ∈ F : T(A) = B}`. Write `q_i = Pr(i ∈ Z) = 2p_i − p_i²`.
For any real weights `w_i`, there is a certificate without a size moment
or a Reimer bound:

```text
ln N − H(Z) ≥ ln N − E ln C(T(Z))
              + Σ_{i∈S} [w_i q_i − ln(1 + exp(w_i))].
```

Use the Gibbs test `f(A) = Σ_{i∈T(A)} w_i − ln C(T(A))`. Each fiber contributes
exactly `exp(Σ_{i∈B} w_i)` to the partition sum, regardless of its size.
Summing over all subsets of `S` instead of just the realized traces gives
`∏_{i∈S}(1 + exp(w_i))`. Independence gives the stated `q_i`. Optimizing
the weights separately gives the equivalent entropy bound
`H(Z) ≤ E ln C(T(Z)) + Σ_{i∈S} h(q_i)`, with endpoint weights understood
as limits. A large fiber costs its log size times its **union-law** mass,
not the worst-case log size, nor its mass under the uniform input.

**A density criterion without either F4 hypothesis.** Suppose the trace
is injective, `m = |S| > 0`, `ln N ≥ 0.99 m ln 2`, and `p_i ≤ 1/2`
on `S`. Set `d = m ln 2 − ln N`. The input trace has entropy `ln N`,
so subadditivity gives `Σ_i (ln 2 − h(p_i)) ≤ d`. The binary entropy
bound `ln 2 − h(u) ≥ 2(u − 1/2)²` follows from `h'' ≤ −4` and continuity.
Cauchy–Schwarz gives `Σ_i p_i ≥ m/2 − √(md/2)`. Taking `w_i = ln 3`
and using `q_i ≥ (3/2)p_i` yields

```text
ln N − H(Z) ≥ m (ln 2 − h(3/4)) − d − (3/2) ln 3 · √(md/2)
            ≥ 0.038 ln N.
```

**The old obstructions.** For the repeated-coordinate cube, retain just
one representative of the repeated block. The trace is injective and
`w_i = ln 3` attains the exact gap `n(ln 2 − h(3/4))`. Already at
`n = 4, M = 16`, the original size-moment condition fails:
`[(1+(3/2)^16)(5/4)^3/2]^4 > 3^19 > exp(2μ)`.
This gives a strict extension at exactly half frequency.

For the separating cube-plus-chain example, retain the `n` cube
coordinates and write `b = 2^n`, `k = n²`. Only the top trace has a
nontrivial fiber, of size `1+k`; its union-law mass is
`1 − (b/(b+k))²(1 − (3/4)^n)`. The correction is therefore `o(1)`,
even though the full size is distorted by the rare tail rows. With
`w_i = ln 3`, the certified gap divided by `ln N` tends to
`1 − h(3/4)/ln 2`, the true limiting value. This example still lies
above half frequency.

[EntropyGap.lean](EntropyGap.lean) checks `entropy_le_trace_tilt` and
`gap_ge_trace_tilt`; the density consequence and examples above are
plain-math arguments. The same Python checker enumerates all
union-closed families on four coordinates and all traces, verifying
the marginal and partition identities exactly and comparing the entropy
bound numerically. The certificate does not show that a trace with a
logarithmic gap exists for every low-frequency family.

### F4 — Sparse and non-injective traces

**Exact support.** Keep the partition sum over the realized traces
`𝒯 = {T(A) : A ∈ F}` in the fiber-corrected test. This improves the
full-cube certificate by exactly `−ln Pr(B ∈ 𝒯)`, where `B` has independent
bits of odds `exp(w_i)`. Sparse traces can make that correction logarithmic.

**Input product moment.** Alternatively use the Gibbs score
`f(A) = ln(4/3) · |T(A)|` with the partition normalized under the uniform
input law. This includes the actual fiber multiplicities instead of paying
an expected log fiber size. Put
`M = E_X (4/3)^|T(X)|` and `P = ∏_{i∈S}(1 + p_i/3)`, the moment of
independent bits with the same input marginals. For `p_i ≤ 1/2` on `S`
and `M ≤ KP`, the resulting bound is

```text
ln N − H(Z) ≥ ln(4/3) · Σ_i (2p_i − p_i²) − ln M
            ≥ (1/15) Σ_i p_i − ln K.
```

Indeed, `2p_i − p_i² ≥ (3/2)p_i`, `ln(1 + p_i/3) ≤ p_i/3`, and
`ln(4/3) = ln(10/9) + ln(6/5) ≥ 1/10 + 1/6 = 4/15` by
`ln x ≥ 1 − 1/x`. Thus `Σ_i p_i ≥ (3/5) ln N` and
`ln K ≤ (1/500) ln N` suffice for a gap of `0.038 ln N`, with no
injectivity or cube-density assumption.

**Example.** In a Boolean cube on `n` independent axes, add one copy of
each of `k` selected axes and retain both copies as well as the other
`r−k` selected axes, with `k ≤ r < n`. The family is union-closed and
all active frequencies are `1/2`. The `r+k` retained coordinates
realize a fraction `2^(−k)` of the cube, with every fiber of size
`2^(n−r)`. The input moment ratio is `K = (50/49)^k`: a duplicated
axis contributes `(1+(4/3)^2)/2` instead of `(7/6)^2`. For
`(n,r,k) = (20d,18d,d)`, both normalized hypotheses hold, even though
the density is exponentially small and the fibers are exponentially
large. The exact-support test, weighting one representative of each
selected axis by `ln 3`, certifies `r(ln 2 − h(3/4))`. If `k=r`, the
optimized full-cube certificate on these same coordinates is negative:
`r(ln 2 − 2h(3/4)) < 0`. Dropping the copies would avoid that loss in
this example.

[EntropyGap.lean](EntropyGap.lean) checks `gap_ge_realized_trace_tilt`
and `normalized_gap_of_trace_product_moment`. Use the commands above to
rerun Lean's axiom audit and the Python checker, which compares both
certificates with the exact union law in the four-coordinate census.
The product-moment criterion is sufficient, not a proof that every
low-frequency family has a suitable trace.

### F4 — Existence of good traces

Call a trace good if its selected frequencies are at most `1/2`,
`Σ_i p_i ≥ (3/5) ln N`, and `ln(M/P) ≤ (1/500) ln N`.
Coordinates outside the support can be dropped without changing these tests.

**Frequency implication.** For `N > 1`, the product-moment gap and
the Chase–Lovett inequality above give
`(1−p)/φ ≤ H(Z)/ln N ≤ 481/500`, where `p = max_i p_i`.
Thus `p ≥ 1 − (481/500)φ = (1481 − 481√5)/1000 ≈ 0.4054513028`.
Universal existence for `p ≤ 1/2` would make this an unconditional
frequency bound (the case `p > 1/2` already satisfies it), above the
reported `0.38289` [bound](LITERATURE.md). On the range below
`1 − (481/500)φ`, the restricted existence claim is equivalent to
there being no nontrivial union-closed family in that range.

**Locality obstruction.** The gap theorem only bounds frequencies on
the selected coordinates. But the [chains from F3](#f3--obstructions-to-global-coupling-gain-substitution)
have gap below `ln 2`, so they admit no good trace once
`(19/500) ln N ≥ ln 2`. Union closure and half-frequency bounds only
on the selected coordinates cannot guarantee existence.

**Size window.** The top row contributes `(4/3)^|S|/N` to `M` when
`S` is contained in the support, and `P ≤ (7/6)^|S|` by the marginal
cap. Hence `ln(M/P) ≥ |S| ln(8/7) − ln N`. With the mass condition
and `Σ_i p_i ≤ |S|/2`, a good trace must satisfy
`(6/5) ln N ≤ |S| ≤ (501/500) ln N / ln(8/7) ≈ 7.504 ln N`.
[EntropyGap.lean](EntropyGap.lean) checks these inequalities in
`trace_moment_ge_top`, `trace_product_moment_le`,
`log_trace_moment_excess_ge`, and `trace_card_window`.

**Four-coordinate census.** Of 4,959 nonempty union-closed families,
52 have no coordinate above half frequency: by `N = 1, 2, 4, 8, 16`,
the counts are `1, 15, 25, 10, 1`. Each consists of all unions of
disjoint nonempty blocks partitioning its support. The checker exhausts
the supported traces and compares `M` with `P` in exact rational
arithmetic. For every `N > 1` in the census, the best `Σ_i p_i / ln N`
with `M = P` is `1/(2 ln 2) ≈ 0.721348`. In any block cube with
`d` blocks, one representative per block gives independent
half-frequency bits, so `M = P` and `Σ_i p_i = d/2 = ln N/(2 ln 2)`.
The degenerate family `{∅}` has a good empty trace. No counterexample
occurs in the census; the unrestricted existence claim remains open.

## F5 — Half-frequency rigidity through six profiles

The exhaustive census finds that a nonempty union-closed family with at
most six distinct nonempty occurrence profiles and no coordinate above
half frequency must be a **block cube**: all unions of disjoint nonempty
blocks partitioning its support. The zero-block cube is `{∅}`. Removing
unused coordinates and retaining one representative of each occurrence
profile preserves the family size, union closure and frequencies: every
row is recovered by replacing each representative by its entire block.
Thus it suffices to enumerate on at most six labeled coordinates. In
particular, a separating family in this range with nonempty support is
either a power set of its support or has a coordinate strictly above half.

This tests the equality question posed by Poonen, as stated in
[Conjecture 14 of Bruhn and Schaudt](https://arxiv.org/html/1309.3297v2#Thmtheorem14).
The half bound alone is already known on up to twelve points and for up
to fifty rows (see Theorem 17 and Corollary 19 in that survey). We claim
neither a new range for Frankl's conjecture nor priority for the equality
case.

### Pruned exhaustive check

[check_half_frequency.cpp](check_half_frequency.cpp) processes row bitmasks
in descending numeric order. At entry to each branch the chosen rows are
union-closed, and every eligible row forms an already chosen union with
each chosen row. When including the largest eligible row `x`, a smaller
eligible row `y` must be dropped if `x | y` is not among the rows now chosen:
that union is at least `x`, so it cannot be added later. The exclude branch
still permits all remaining eligible rows. For point `i`, if `a` of the
current `s` rows contain it and at most `b` eligible rows avoid it,
`2a > s + b` rules out every completion at or below half for that point.
Adding a containing row only increases the excess of containing over
avoiding rows. These rules cannot discard an eligible solution.

For each leaf the checker groups equal nonzero profiles, reconstructs all
unions of the corresponding blocks, and compares the result with the leaf.
It also checks the counts against the Stirling numbers `S(n+1,d+1)` for
`d` blocks on `n` labeled points: add one dummy point to mark the block of
unused coordinates. All 877 nonempty qualifying families on six labeled
points are block cubes:

| Family size | 1 | 2 | 4 | 8 | 16 | 32 | 64 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Families | 1 | 63 | 301 | 350 | 140 | 21 | 1 |

### Full five-coordinate frequency census

[check_frequency_census.py](check_frequency_census.py) uses the unpruned
union-closure generator from F2 to enumerate every family, without the
half-frequency cutoff. The nonempty totals agree with
[OEIS A102897](https://oeis.org/A102897) minus the empty family.
On five points, 203 of 2,771,103 nonempty families are at or below half;
their counts agree with the pruned check. Over families with nonempty
support, the exact minimum peak counts for sizes 1 through 32 on five
labeled points, allowing unused points, are:

```text
1 1 2 2 3 4 4 4 5 6 7 7 8 8 8 8
9 10 11 12 12 13 13 14 14 15 15 16 16 16 16 16
```

For example, the size-23 minimum of 13 is attained by the construction of
Renaud listed in [Section 8 of the survey](https://arxiv.org/html/1309.3297v2#S8).
This table is restricted to five coordinates; it does not give lower
bounds for larger universes.

From the repository root, run the two exact computations:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 programs/frankl/check_frequency_census.py
c++ -std=c++20 -O3 -Wall -Wextra -Werror programs/frankl/check_half_frequency.cpp -o frankl-half
./frankl-half
```

The six-profile bound is computer-checked, not proof-assistant-verified.
It does not establish equality rigidity on larger supports or imply
universal existence of the F4 traces.

## F6 — Trace certificates against input subadditivity

Jiang shows that pointwise product reductions stop near `0.38289`
([Proposition 4.1](https://arxiv.org/abs/2609.08291)), so a better bound
must use exact union closure. F6 asks whether the F4 trace certificate does.

Fix a trace `S`. Let `pᵢ` be the frequencies on `S`, `p` the global maximum,
and `qᵢ = 2pᵢ − pᵢ²`. Let `L_X` and `L_Z` be the mean log fiber size
`E ln C(T(·))` under the uniform and union laws. Optimizing the F4 weights
gives the union-side bound `H(Z) ≤ L_Z + ∑ h(qᵢ)`. The input side always
gives `ln N ≤ L_X + ∑ h(pᵢ)`.

Boppana's inequality `h(y²) ≥ φ y h(y)` at `y = 1 − pᵢ` gives
`h(qᵢ) ≥ φ(1 − p) h(pᵢ)`. Therefore:

1. **Loophole condition.** If a trace certificate contradicts Chase–Lovett,
   `L_Z + ∑ h(qᵢ) < φ(1 − p) ln N`, then `L_Z < φ(1 − p) L_X`.
2. **Constant fibers never help.** If all realized fibers have one size, then
   `L_Z = L_X ≥ 0`. For `p ≥ 1 − 1/φ`, the certificate never contradicts
   Chase–Lovett. Injective traces, including the dense traces and the
   repeated-cube example of F4, are covered.

So the full-cube trace route can improve the constant only on traces whose
union law puts much more mass on small fibers than the uniform law. The
dense-trace bound `p ≥ 0.4054513…` is weaker than the bound from
subadditivity alone: `ln N ≥ 0.99 |S| ln 2` gives `h(p) ≥ 0.99 ln 2`, so
`p > 0.44`.

[TraceDominance.lean](TraceDominance.lean) proves both items from
Boppana's inequality, stated as the hypothesis `Boppana`. It is the `k = 2` case of the
inequality formalized by [Ho](https://arxiv.org/abs/2601.19327); it is not
reproved here. The axiom footprint is `[propext, Classical.choice, Quot.sound]`.

[check_trace_dominance.py](check_trace_dominance.py) checks the per-coordinate
inequality and the loophole condition on every trace of every family with at
least two members on four points (74,145 traces). It also checks 3,000 random
families on six points and 300 on eight. `L_Z < L_X` occurs (ratio as low
as `0.17`), but `L_Z < φ(1 − p) L_X` never occurs. Every such small family
has `p ≥ 1/2`, so this is weak evidence about counterexamples. The
realized-support and product-moment certificates are not covered by item 2.

From the repository root, run:

```sh
python3 programs/frankl/check_trace_dominance.py
proof="$PWD/programs/frankl/TraceDominance.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

## F7 — Trace-measurable certificates

Use the F6 notation, and write `π` for the law of `T(Z)`. For any score
`f(T(A))` depending only on the trace, its Gibbs upper bound for `H(Z)`
satisfies

```text
ln Σ_B C(B) exp(f(B)) − Σ_B π(B) f(B) ≥ H(T(Z)) + L_Z.
```

Indeed, the difference is the relative entropy of `π` to the trace law
proportional to `C(B) exp(f(B))`. Equality is attained by
`f(B) = ln(π(B)/C(B))`: all realized traces have positive union mass
by the diagonal pairs. The right side is the entropy of the law that
draws `T(Z)` and then samples uniformly in its fiber.

The realized-support F4 bound fits this formula with score
`Σ_{i∈B} w_i − ln C(B)`. Enlarging its partition sum to the cube gives
the full-cube bound. The F4 product-moment bound uses score
`Σ_{i∈B} w_i` with the original multiplicities. Thus all three bounds
are at least `H(T(Z)) + L_Z`, even after optimizing the weights.

By [Chase–Lovett, Claim 4.1](https://arxiv.org/abs/2211.11689), the iid
traces obey `H(T(Z)) ≥ φ(1 − p) H(T(X))`, where `p` is the global maximum
frequency (the trace maximum also suffices). Since
`ln N = H(T(X)) + L_X`, a certificate can beat `φ(1 − p) ln N` only if
`L_Z < φ(1 − p) L_X`. In particular, constant fibers cannot do so for
`p ≥ 1 − 1/φ`; injective traces cannot do so for any `p`. This is a
necessary condition, not a proof that lighter fibers would suffice.
Scores that distinguish rows within a fiber, or bounds using exact union
closure beyond the trace, are not ruled out by this test.

[TraceMeasurable.lean](TraceMeasurable.lean) checks weighted Gibbs and
the fiber implication, taking the trace entropy growth bound as a
hypothesis. Both theorems depend only on
`[propext, Classical.choice, Quot.sound]`.

[check_trace_measurable.py](check_trace_measurable.py) checks the three
bounds (minimizing the realized-support and product-moment objectives by
coordinate descent) and trace entropy growth on 79,344 traces of all 4,959
nonempty union-closed families on four points. This includes the empty trace
and singleton families. It tests the lighter-fiber condition there and on
128,000 traces from 2,000 width-six samples, 51,200 from 200 width-eight
samples, and 16,388 from 45 structured families
`P(U) ∪ {U ∪ T : ∅ ≠ T ⊆ S}` on disjoint nonempty `U,S` of total width
at most ten. No negative margin was found. The minimum is zero at
injective traces; the smallest margin with `L_X > 0` and `p < 1` is
`2.01208e−6` for `|U| = 1`, `|S| = 9` and trace `S`.
For this construction with `|U| = 1` and general `|S| ≥ 1`,
`N = 2^|S| + 1`, `1 − p = 1/N`, `L_X = 2 ln 2/N`, and
`L_Z = 4 ln 2/N²`. Its margin is positive but tends to zero as
`p → 1`. The census does not settle nonconstant fibers in general.

From the repository root, run:

```sh
python3 programs/frankl/check_trace_measurable.py
proof="$PWD/programs/frankl/TraceMeasurable.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

## F8 — Closure-preserving row deletion

Can we reduce a near-half family to a smaller union-closed family without
raising its peak frequency? Let `F_n = {∅} ∪ {A ⊆ [n] : |A| ≥ 3}`.
Its size is `N = 2^n − n − binom(n,2)`, and all points occur in exactly
`c = 2^(n−1) − n` rows. For `n ≥ 4`, it has full support and distinct
occurrence profiles, no singleton or pair, and peak `p = c/N > 1/2`
converging to half. Its size is odd for `n ≡ 1,2 (mod 4)`.

For any nonempty proper union-closed `G ⊂ F_n` with peak at most `p`,
let `D = F_n \ G`, `m = |D|`, and `c_D(i)` count its rows containing `i`.
Since the count in `G` is at most `p|G|`, subtraction gives
`c_D(i) ≥ p m` for **every** point. Thus the rank sum
`s = Σ_{A ∈ D} |A| ≥ n p m > nm/2`.

### Missing-point lemma

For any finite union-closed `G` and any nonempty set `A ∉ G`, some
`i ∈ A` belongs to no retained row contained in `A`: otherwise those
retained rows have union `A`. Conversely, for a nonempty deleted `A`,
such a point prevents a retained pair from forming `A`. Thus these
points characterize closure after deletion from a union-closed family
(the empty row cannot be the union of any retained pair if deleted).

Some deleted row `A` has size `a ≥ ceil(np)`. The missing point forces
all subsets of `A` containing it and having size at least three to be
deleted. This gives `m ≥ 2^(a−1) − a`. Fixing a triple containing the
point and counting its supersets instead gives `m ≥ 2^(a−3)`.
[RowDeletion.lean](RowDeletion.lean) checks the missing-point lemma
and the resulting bound `m ≥ 2^(floor(n/2)−2)` (natural subtraction),
assuming each starting frequency is above half. It checks the averaging
step by double-counting incidences. It does not check the exact starting
frequency formula or the stronger edge estimate below.

### A quarter of the cube asymptotically

Let `e` count edges of the Boolean cube with both endpoints in `D` and
let `t` count its deleted triples. A deleted set `A` of size at least
four has at least `|A|−1` deleted immediate predecessors: remove any
point other than its missing point. Only deleted triples can lose three
predecessors instead of one. Counting each edge from the larger end
gives `s ≤ e + m + 2t`; using the coarser three-exception bound gives
`s ≤ e + 3m`.

The standard cube edge bound is `2e ≤ m log₂ m`. To see it by induction,
split a coordinate into slices of sizes `a ≤ b`. There are at most `a`
crossing edges, and `a log₂ a + b log₂ b + 2a ≤ m log₂ m` for `m = a+b`:
binary entropy on `[0,1/2]` lies above its chord from `(0,0)` to `(1/2,1)`.
Use `0 log₂ 0 = 0`. The coarse bound and `s > nm/2` give `m > 2^(n−6)`.
Now the finer bound gives `log₂ m > n−2−4t/m`, with
`t/m ≤ binom(n,3) 2^(6−n) = o(1)`. Consequently every nonworsening
proper restriction costs at least `(1/4 − o(1)) N` deleted rows.

The only rows individually removable in the original family are the
empty row and triples; every larger row is the union of two proper
subrows of size at least three. Deleting only originally removable rows
cannot work for `n ≥ 6`: the deleted rows would have average rank at
most three, contradicting `s/m > n/2`.

### Exhaustive check

[check_row_deletion.py](check_row_deletion.py) reuses the F2 generator
to enumerate all union-closed subfamilies of `F_n` on three to five
labeled points, including subfamilies whose support shrinks. It compares
peak ratios by exact integer cross multiplication and checks the rank
and edge bounds on every candidate with nonworsening peak.

| Width | Proper closed subfamilies with nonempty support | Peak | Minimum deletions | Optima |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 1 | `1/2` | None | 0 |
| 4 | 39 | `2/3` | 3 | 4 |
| 5 | 10069 | `11/17` | 12 | 15 |

```sh
PYTHONDONTWRITEBYTECODE=1 python3 programs/frankl/check_row_deletion.py
proof="$PWD/programs/frankl/RowDeletion.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

These examples are above half. They neither refute Frankl nor rule out
a deletion theorem that uses the strict counterexample assumption.

## F9 — Half-frequency rigidity through seven profiles

A SAT certificate extends F5 by one profile. Every nonempty union-closed
family with at most seven distinct nonempty occurrence profiles and no
coordinate above half frequency is a block cube. By the F5 reduction it
suffices to treat a separating family on `n ≤ 7` points whose union is
the full row: such a block cube is the whole power set.

[TightFamily.lean](TightFamily.lean) checks the two facts that make the
census meaningful. Block cubes are union-closed with `2^d` rows, and each
point of their support is at exactly half. A qualifying family without
the empty row would become a strict counterexample on adjoining it.

### Certificate

[check_half_frequency_sat.py](check_half_frequency_sat.py) writes a CNF
with one variable per row of the cube on `n` points. It asserts the full
row, union closure, at most half at each point (a sequential counter), a
row separating each pair of points, and some missing row. Lex-leader
clauses for the transpositions of points remove symmetric copies. They
use one row order, so the lexicographically least relabeling satisfies
all of them. CaDiCaL proves the formula unsatisfiable and drat-trim
checks the DRAT proof:

| Points | Variables | Clauses | CaDiCaL | drat-trim |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 296 | 875 | 0.00 s | 0.06 s |
| 5 | 912 | 3,822 | 0.01 s | 0.07 s |
| 6 | 2,608 | 16,494 | 0.53 s | 0.44 s |
| 7 | 7,072 | 71,283 | 29 s | 23 s |

Removing the last clause leaves the power set, and the solver finds it.

```sh
pip install python-sat  # cardinality encoding
python3 programs/frankl/check_half_frequency_sat.py 7 w7.cnf
cadical w7.cnf w7.drat
drat-trim w7.cnf w7.drat
proof="$PWD/programs/frankl/TightFamily.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

The SAT result is solver-checked, not proof-assistant-verified. Eight
points did not finish (see the
[graveyard](GRAVEYARD.md#f9--scaling-the-half-frequency-census)).

## F10 — Half-frequency rigidity through eight profiles

Every nonempty union-closed family with at most eight distinct nonempty
occurrence profiles and no coordinate above half frequency is a block
cube. As in F9, it suffices to show that a separating half-frequency family
on eight points containing the full row is the power set.

### Small rows

[SmallRows.lean](SmallRows.lean) proves two facts for a union-closed
family `F` with every point at most half:

- **Singletons.** If `{a} ∈ F`, then `X ↦ X ∪ {a}` is a bijection from the
  rows avoiding `a` onto the rows containing it. The rows avoiding `a` form
  a union-closed family on the other points. It contains the full row less
  `a`, separates the other points, and has each of them at most half
  (`half_filter_notMem`, `erase_mem_filter`). By F9 it is the power set on
  seven points, so `F` is the power set (`eq_powerset`). The eight-point
  census may therefore exclude singleton rows.
- **Pairs.** If `{a, b} ∈ F`, the rows containing both points number at
  least the rows avoiding both: otherwise `a` and `b` together lie in more
  than `|F|` rows. So `Y \ {a, b} ∈ F` whenever `{a, b} ⊆ Y ∈ F`
  (`sdiff_pair_mem`).

The common step is `sdiff_mem`: if a row `p` has at least as many rows
disjoint from it as rows containing it, then `X ↦ X ∪ p` is onto the rows
containing `p`.

### Certificate

[check_half_frequency_cubes.py](check_half_frequency_cubes.py) adds both
facts to the F9 CNF as clauses. It splits the formula into 85 cubes by
the first present pair row (28 cubes), else the first present triple row
(56 cubes), else no row of size one to three (1 cube). Every assignment
satisfies exactly one cube. Kissat 4 proves each cube unsatisfiable and
drat-trim checks each DRAT proof:

| Points | Variables | Clauses | Cubes | UNSAT and VERIFIED | Wall time, 5 jobs |
|---:|---:|---:|---:|---:|---:|
| 7 | 7,072 | 71,962 | 57 | 57 | 11 s |
| 8 | 18,432 | 311,053 | 85 | 85 | 22 min |

At eight points drat-trim used 59 CPU minutes in total; the slowest cube
took 400 seconds to check.

```sh
pip install python-sat
cd programs/frankl
python3 check_half_frequency_cubes.py 8 w8
./check_half_frequency_cubes.sh w8 5   # kissat and drat-trim on PATH
proof="$PWD/SmallRows.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

The SAT result is solver-checked, not proof-assistant-verified. The Lean
lemmas and F9 justify the clause families and the cube split; the
lex-leader argument is that of F9.

## F11 — Pair-row induction and small-row covers

Work in the separating profile quotient as in F5: let `U` be the full
row of a nonempty union-closed family `F` with every point at most half.
[SmallRows.lean](SmallRows.lean) checks two results for arbitrary `|U|`.

### Pair-row induction

Let `p = {a,b} ∈ F` with `a ≠ b`, and let `G_i = {X ∈ F : i ∉ X}`. By F10, adding
and removing `p` gives inverse bijections between rows avoiding and
containing `p`. Rows avoiding exactly one endpoint occur once in the sum of the
two slice counts, and rows avoiding both occur twice. The two omitted
and double-counted classes have the same size, even when restricted to
rows containing an outside point `i`. Thus

- `|G_a| + |G_b| = |F|`. Since both endpoints are at most half in `F`,
  both slices have size `|F|/2`.
- For `i ∉ p`, `count(G_a,i) + count(G_b,i) = count(F,i)`. The remaining
  endpoint is at most half in each slice: on the rows in `G_b` containing
  `a`, erase `a` injectively via `X \ p = (X ∪ p) \ p ∈ F`.

If either slice is at most half at every point, rigidity on one fewer
profile implies rigidity of `F` (`eq_powerset_of_pair_induction`). For
example, `G_b` is union-closed and has full row `U \ {b}`: a row
containing `a` but not `b` exists by separation and equal slice sizes,
and its union with `U \ p` is the required row. Subtracting `p` keeps
separation between outside points, and `U \ p` separates each such point
from `a`. If `G_b` is the power set, then `{a} ∈ G_b`. Erasing `a`
from `p` gives `{b} ∈ F`, and the F10 singleton splitting lemma lifts
the power set back to `F`.

In particular, induction applies when one slice has no larger count
than the other at every outside point, including when the counts agree.
In a minimum-profile counterexample, both slices for **every** pair row
must fail the half bound. The count identity then forces two distinct
outside points: one strictly over half in `G_b` and strictly under in
`G_a`, and one with the roles reversed (`exists_crossed_count_of_pair`).
The remaining gap is to rule out these crossed overloads or find a
different reduction in that case, and to handle families with no
singleton or pair row.

### Small-row cover

If every point of `U` is in a singleton or pair row, then `F` is the
power set (`eq_powerset_of_small_row_cover`). In particular, this holds
if singleton and pair rows generate the family by unions.

Suppose a point `a` has no singleton row. A covering pair `{a,b}`
exists, and `b` has no singleton either, since erasing it from the pair
would give `{a}`. Any different pair meeting `{a,b}` would leave one
of those two missing singletons upon subtraction from `{a,b}`. Take a
minimum-size row distinguishing `a` from `b`. Any outside point in it
is covered by a small row disjoint from `{a,b}`; subtracting that row
preserves the distinction and reduces size. So the distinguishing row
is itself a singleton, a contradiction. Thus all singletons are present.
Erasing a singleton from itself gives the empty row (already present
when `U = ∅`); unions give the rest of the power set.

This is a conditional structural result, not a resolution at nine
profiles. The Lean check is the F10 `SmallRows.lean` command above.

## F12 — Partial nine-profile SAT census

**Nine-profile rigidity remains open.** The search found no counterexample
and ruled out the cubes listed in [f12_verified_cubes.txt](f12_verified_cubes.txt).
In particular, `c246` rules out the entire case with no nonempty row of size
at most four. All cases are on the separating profile quotient.

### Encoding and split

[check_half_frequency_nine.py](check_half_frequency_nine.py) uses the F9
encoding for the full row, union closure, separation, frequency at most
half, and a missing row, with the same transposition lex-leaders. The
following reductions apply to a minimum-profile counterexample using F10
at eight profiles and the lemmas in [SmallRows.lean](SmallRows.lean):

| Reduction | Lean lemmas |
| --- | --- |
| No singleton row: the avoiding slice reduces to eight profiles, then rigidity lifts. | `half_filter_notMem`, `erase_mem_filter`, `eq_powerset` |
| Subtract any present pair from each row containing it; distinct present pairs are disjoint because subtracting an intersecting pair would leave a singleton. | `sdiff_pair_mem`, `sdiff_pair_mem_of_mem` |
| Some profile lies in no singleton or pair row. | `eq_powerset_of_small_row_cover` |
| Each slice avoiding one endpoint of a present pair is strictly over half at some outside profile, hence strictly under half at the other slice's witness. | `eq_powerset_of_pair_induction`, `exists_crossed_count_of_pair` |

For the last reduction the CNF shares one cardinality test per ordered
endpoint and outside profile. A slice avoiding an endpoint overloads a
profile exactly if present candidate rows avoiding the profile plus
absent candidate rows containing it number less than half the candidate
rows of the slice. The opposite strict underload follows from F11's
count identity and the global half bound, without a second counter.

The first present pair, else first present triple, else first present
quadruple, gives 36, 84, and 126 cubes respectively. The last cube has
none of those rows. Thus the 247 cubes are disjoint and exhaustive.
The base has 46,601 variables and 1,349,274 clauses before cube units;
pair cubes add the overload tests, giving 184,841 variables and
3,252,450 clauses.

### Bounded results

| Run | Cubes scheduled | DRAT-verified | Solve timeout | DRAT-check timeout | Not run |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial (150 min, no solve cap) | 247 | 45 | 8 | 0 | 194 |
| Sweep (75 min, 300 s per solve) | 194 | 27 | 94 | 3 | 70 |
| **Combined** | **247** | **72** | **102** | **3** | **70** |

The verified list covers 35 pair cubes, 14 triple cubes, 22 quadruple
cubes, and `c246`. All eight initial timeouts were triple cubes;
57 of the 84 triple cubes timed out across the two runs. Kissat reported
UNSAT for `c177`, `c178`, and `c182`, but their DRAT checks did not
finish within the sweep budget, so none counts as certified. Neither run
found a SAT model.

### Reproduction

Use python-sat 1.9.dev25, Kissat 4.0.4, and drat-trim at commit
`2e3b2dc`. The recorded runs used eight jobs. The second command
attempts only cubes marked `not-run` in the first run, reusing any
existing CNFs and generating the rest. Its per-cube cap applies to
Kissat, not to proof checking.

```sh
python3 -m pip install python-sat==1.9.dev25
python3 -B programs/frankl/check_half_frequency_nine.py w9 --jobs 8 --seconds 9000
python3 -B programs/frankl/check_half_frequency_nine.py w9 --resume-not-run --jobs 8 --solve-seconds 300 --seconds 4500
```

Kissat writes a DRAT proof for each UNSAT cube, and only a proof with
`s VERIFIED` from drat-trim counts as certified. The Lean check is the
F10 `SmallRows.lean` command above; the SAT certificates are not checked
in Lean.

## F13 — Tight traces and three more nine-profile cubes

**Nine-profile rigidity remains open.** F13 refutes three quadruple cubes
of the F12 split (`c120`, `c141`, `c176`) without a SAT solver and removes
no triple cube: a lone three-point row admits no local certificate (see
the [graveyard](GRAVEYARD.md#f13--subtracting-a-lone-triple-row)). After
F13, 172 of the 247 cubes are neither DRAT-certified nor script-refuted:
1 pair, 70 triple, and 101 quadruple cubes.

The three cubes are script-checked by two independent implementations.
They are not DRAT-certified and not Lean-certified. Only the generic
tight-trace step below is checked in Lean.

### Tight traces

Let `F` be union-closed, `V` a set of points each in at most half of the
rows, and `w ≥ 0` weights on `V`. For `Y` disjoint from `V` put
`K_Y = {S ⊆ V : S ∪ Y ∈ F}` and
`val_w(K) = Σ_{S ∈ K} (2 w(S) − w(V))`.

**Lemma.** Each nonempty `K_Y` is union-closed and closed under union
with every row of `F` inside `V`. If `val_w(K_Y) ≥ 0` for every `Y`, then
`val_w(K_Y) = 0` for every `Y`; in particular the rows inside `V` form a
family of value zero.

*Proof.* `(S ∪ Y) ∪ (T ∪ Z) = (S ∪ T) ∪ (Y ∪ Z)` gives both closure
claims (`Z = Y`, and `Z = ∅`). Grouping rows by their part outside `V`,
`Σ_Y val_w(K_Y) = Σ_{X ∈ F} (2 w(X ∩ V) − w(V)) = Σ_{i ∈ V} w_i (2 count(i) − |F|) ≤ 0`.
A sum of nonnegative terms that is at most zero has every term zero. ∎

[TightTrace.lean](TightTrace.lean) checks the lemma for arbitrary `F`,
`V`, `w` (`union_mem_fibre_of_subset`, `unionClosed_fibre`,
`val_fibre_eq_zero`, `val_fibre_empty_eq_zero`). This is the equality
case of Poonen's weight criterion for FC-families; we claim no novelty.

Let `B` and `A` be rows inside `V` known present and known absent. A cube
is refuted by `(V, w)` if

1. `val_w(K) ≥ 0` for every nonempty union-closed `K ⊆ P(V)` closed
   under union with each set of `B`, and
2. `val_w(K) > 0` for every such `K` that contains `B` and avoids `A`.

For `|V| = 1, 2` with `B` a singleton or pair row and `w = 1`, the
value-zero families are exactly those containing `∅`, which recovers
`sdiff_mem` of F10.

### Cubes refuted

Literals are derived by unit propagation on `base(9)`, a subset (up to
auxiliary renaming) of the F12 CNF: the cardinality encodings are
dropped, and half frequency is applied as a direct count on row
variables.

| Cube | First row | Refutation | Checked how |
| --- | --- | --- | --- |
| `c120` | `{0,1,2,3}` | Refuted by unit propagation (union closure, lex-leaders) then the half-frequency count: all 382 rows of size at least four are forced; point 0 lies in 219, at most 164 avoid it. | Clause propagation and an independent semantic propagator |
| `c141` | `{0,2,3,4}` | Refuted by unit propagation (union closure, lex-leaders) then the half-frequency count: propagation alone forces 246 rows; point 2 lies in 159, at most 149 avoid it. | Clause propagation and an independent semantic propagator |
| `c176` | `{1,2,3,4}` | Propagation forces `V = {1,…,5}` and its five 4-subsets and excludes sizes one to three. With `w = 1` the minimum value is 0 over all 1,410,686 families of condition 1 and 15 over those of condition 2. | Top-down enumeration in C and bottom-up enumeration in Python |

The certificate search covers `|V| = 4, 5`, point sets with at least two
known nonempty rows inside, and weights in `{0,…,3}`. Within that range
no other cube outside [f12_verified_cubes.txt](f12_verified_cubes.txt)
is refuted.

### Reproduction

No solver or package is needed: [pysat_stub](pysat_stub/pysat/card.py)
stands in for python-sat and drops every cardinality encoding.

```sh
cd programs/frankl
gcc -O2 -o check_tight_trace_types check_tight_trace_types.c
python3 -B check_tight_trace_up.py up.json
python3 -B check_tight_trace_local.py local.json up.json
python3 -B check_tight_trace_verify.py up.json local.json   # 3 cubes settled: c120 c141 c176
python3 -B check_triple_obstruction.py
proof="$PWD/TightTrace.lean"
cd /path/to/formal-conjectures
lake env lean -DwarningAsError=true "$proof"
```

`check_tight_trace_up.py` propagates the clauses of `base(9)`;
`check_tight_trace_local.py` propagates the definitions directly and
searches for certificates; `check_tight_trace_verify.py` accepts a cube
only if the clause-derived literals support the claim and its own
enumeration confirms both conditions.

### Three triples force a cube factor

Let `F` be union-closed, let `V = {a,b,c,d}`, and suppose three distinct
triples in `V` belong to `F`. Relabel so that their common point is `a`.
If each point in `V` occurs in at most half of `F`, then **every nonempty
trace fiber on `V` is the full power set of `V`**. In particular
`F = {Y ∪ S : Y ∈ G, S ⊆ V}`, where `G = {X ∖ V : X ∈ F}` is
union-closed. No frequency assumption on the outside points is needed.

Use F13 with weights `(3,2,2,2)`. The [finite Lean certificate](ThreeTriples.lean)
checks that any union-closed family of subsets of `V` absorbing unions
with the three triples has nonnegative weighted excess. At zero excess
the only nonempty possibilities are the full power set and the
12-row family consisting of all subsets of `{b,c,d}` together with
the three triples and `V`. The corresponding point counts are
`(8,8,8,8)` and `(4,7,7,7)`, respectively. Thus a full fiber
contributes zero to `2 count(F,b) − |F|`, and an exceptional fiber
contributes two. Tightness of each fiber follows from F13; the half
bound at `b` then excludes every exceptional fiber.

In particular, no family with no singleton rows can contain three triples
on four points all of which are at most half. This is a structural
reduction, not a new nine-profile cube count. Lean checks the finite
weighted inequality, the list of possible tight masks, and the exception's
counts; the cube-factor deduction above is a plain-math argument.
From the repository root, with Lean 4.33.1 (no Mathlib dependency), run:

```sh
lean -DwarningAsError=true programs/frankl/ThreeTriples.lean
```
