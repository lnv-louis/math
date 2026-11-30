# Attack lines

| ID | Status | Test |
| --- | --- | --- |
| F1 | Killed | For some element `i` and member `S` containing it, can `X ↦ X ∪ S` inject the avoiding fiber into the containing fiber? Test above the small-family threshold with a triple and no smaller nonempty members. [Result](RESULTS.md) and [graveyard](GRAVEYARD.md). |
| F2 | Killed | Allow a different containing row for each avoiding row, with each pair related by inclusion. The nonempty unions of five-cycle edges have a Hall-deficient subset at every point. [Result](RESULTS.md#f2--hall-obstruction-for-inclusion-matching) and [graveyard](GRAVEYARD.md#f2--inclusion-matching). |
| F3 | Killed | Compare independent and global couplings on exact union-closed families via the gain substitution `H(ν₀) ≤ H(ν_*) − Δ ≤ ln N − Δ`. Any coupling gain is dominated by the independent gap `ln N − H(ν₀)`; chains make that gap `< ln 2` (`o(ln N)`), and Boolean cubes make Jiang's `V / (16 ln² N)` boost decay as `O(1/n)` even at `p = 1/2`. [Result](RESULTS.md#f3--obstructions-to-global-coupling-gain-substitution) and [graveyard](GRAVEYARD.md#f3--global-coupling-gain-substitution). |
| F4 | Partial result | A one-point size-moment bound gives an independent union entropy gap of at least `0.07804 ln N` at `p ≤ 1/2`, and a frequency bound of about `0.44088` on the moment class. Unweighted linear size tests can certify only `O(1)` on families with a true gap of order `ln N`, even with distinct occurrence profiles and `p → 1/2` from above. [Result](RESULTS.md#f4--an-independent-entropy-gap-from-size-moments) and [graveyard](GRAVEYARD.md#f4--unweighted-linear-size-tests). |
| F4 (traces) | Partial result | A fiber-corrected weighted trace certifies a logarithmic gap on dense injective traces without a size moment or Reimer's inequality. It also recovers the limiting gap on the two unweighted-tilt obstructions. [Result](RESULTS.md#f4--fiber-corrected-trace-tests). |
| F4 (sparse traces) | Partial result | Normalizing on realized support credits missing patterns. An input product-moment cap gives a `0.038 ln N` gap for sparse traces with large fibers. Universal existence of such traces under the global half-frequency bound would imply `p ≥ 0.4054513…`. [Certificate](RESULTS.md#f4--sparse-and-non-injective-traces), [existence bounds](RESULTS.md#f4--existence-of-good-traces), and [graveyard](GRAVEYARD.md#f4--universal-good-traces). |
| F5 | Finite result | An exhaustive search through six distinct nonempty occurrence profiles finds only block cubes when every frequency is at most half. The full five-coordinate census also gives the minimum peak count at each family size. [Result](RESULTS.md#f5--half-frequency-rigidity-through-six-profiles). |

It remains open whether the tilted support deficit offsets the fiber
correction for some trace in every low-frequency family. The general
low-frequency gap and the direct non-independent coupling route remain open.
