# Literature map

Problem: [Erdős Problem 20](https://www.erdosproblems.com/20), $1000.
`f(n,k)`: least `m` such that every `n`-uniform family of `m` sets has a
`k`-sunflower. Conjecture: `f(n,k) < c_k^n`.

## Upper bounds

| Bound | Source |
| --- | --- |
| `(k-1)^n n!` | Erdős–Rado 1960 (Lean proof cited in formal-conjectures) |
| `(C k log n log log n)^n` | Alweiss–Lovett–Wu–Zhang, [1908.08483](https://arxiv.org/abs/1908.08483) |
| `(C k log(kn))^n` | Rao, [1909.04774](https://arxiv.org/abs/1909.04774) |
| `(C k log n)^n` | Bell–Chueluecha–Warnke, [2009.09327](https://arxiv.org/abs/2009.09327) |
| spread lemma, second-moment proof | Mossel–Niles-Weed–Sun–Zadik, [2209.11347](https://arxiv.org/abs/2209.11347) |
| short proof of the robust sunflower bound | Rao survey, [2509.14790](https://arxiv.org/abs/2509.14790) |
| fixed base for each petal count, including in word space | OpenAI, [An exponential bound for sunflowers](https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026) (with [Lean proof](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Sunflower/FixedBase.lean)); does not assert `D = r` |

Unrefereed claims: Fukuyama, [2212.13609](https://arxiv.org/abs/2212.13609)
("conjecture proven", `(ck^4)^n`) and [2510.19037](https://arxiv.org/abs/2510.19037)
(`(ck^2 ln n / ln ln n)^n`). We treat both claims as unverified.

## Small values and constructions (k = 3 unless stated)

| Fact | Source |
| --- | --- |
| max sunflower-free 2-uniform: 6 (two triangles) | folklore |
| max sunflower-free 3-uniform: 20 | classical; cited in [2609.06175](https://arxiv.org/abs/2609.06175) |
| `54 ≤` max 4-uniform `≤ 83` (computer) | Axante et al., [2609.06175](https://arxiv.org/abs/2609.06175) |
| `39 ≤ f(3,4)-1 ≤ 49`; recursive lower bounds for all `(w,k)` | same |
| span `sp(3,4)=39`, `f(3,4) ≤ 130` | Wood, [2611.13495](https://arxiv.org/abs/2611.13495) |
| growth rate `≥ 10^{1/2}` per element via products | Abbott–Hanson–Sauer 1972 |

## Neighbours (not the uniform problem)

- Erdős–Szemerédi (non-uniform, subsets of `[n]`, `c_k < 2`): proved for all
  `k` by Bucić–He–Lee, [2610.26686](https://arxiv.org/abs/2610.26686);
  `k=3` from cap sets. Naslund–Sawin [1606.09575](https://arxiv.org/abs/1606.09575),
  improved in [2606.30593](https://arxiv.org/abs/2606.30593). These do not
  bound the uniform `f(n,k)` by `c^n`.
- Bounded VC-dimension: Fox–Pach–Suk [2103.10497](https://arxiv.org/abs/2103.10497),
  Balogh et al. [2408.04165](https://arxiv.org/abs/2408.04165).
- Spread notions: Spiro [2106.11882](https://arxiv.org/abs/2106.11882),
  Kupavskii–Zakharov [2203.13379](https://arxiv.org/abs/2203.13379).

## Barrier to keep in mind

The spread approach loses a `log n` factor in the base; the robust-sunflower
version is sharp up to lower-order terms (ALWZ), so any constant-base proof
must use a property of sunflowers that robust sunflowers lack.

## Left to Solve

Root [`Erdos20.erdos_20`](https://lefttosolve.com/api/problems/Erdos20.erdos_20)
has reductions `R1` (colouring to a word-space statement) and `R2`
(spread reduction). Step `R2.H2` asks for a constant spread parameter `r`.
