# R(C4, K_{1,102}) = 113 in Lean (Palomar package)

A Lean 4 package for the [Palomar registry](https://palomar-registry.org).
It proves two statements, with no `sorry` and only the axioms
`propext`, `Quot.sound` and `Classical.choice`:

- `Erdos552.ramsey_C4_star_upper_of_even`: for every even m ≥ 4, every graph
  on m² + m + 3 vertices contains C4, or its complement contains K_{1,m²+2}.
  This is a special case of L. Boza, arXiv:2409.12770v1, Theorem 5.
- `Erdos552.ramsey_C4_star_102`: R(C4, K_{1,102}) = 113. The upper bound is
  the case m = 10 (Boza v1, Proposition 12). The lower bound is a C4-free
  10-regular graph on 112 vertices ([witness](../values/witness112.edges)),
  checked by the Lean kernel.

This package proves no case of Erdős #552(ii), which is open.

| File | Purpose |
| --- | --- |
| `Challenge.lean` | The two statements, with `sorry` (what Palomar compares against) |
| `Solution.lean` | The same statements, proved |
| `RamseyC4Star/Basic.lean` | C4 copies as two common neighbours; stars as degree |
| `RamseyC4Star/UpperBound.lean` | The parity argument for even m |
| `RamseyC4Star/Witness.lean` | The 112-vertex witness as a neighbour table and its kernel checks |
| `comparator.json`, `formalization.yaml` | Palomar submission files |

Build: `lake build` in this folder (Lean v4.35.0-rc2, Mathlib `v4.35.0-rc2`).
Check: `./scripts/verify-comparator.sh` (needs `bwrap`).
CI: `.github/workflows/erdos552-palomar.yml` at the repository root.

Submit at https://submit.palomar-registry.org/ with this folder as the
selected project. Only a responsible maintainer submits, and registration
is the submitter's decision after review.
