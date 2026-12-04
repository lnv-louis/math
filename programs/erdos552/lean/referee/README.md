# Erdős 552(ii): referee lemmas

Run `lake build` with Elan and the pinned toolchain. On macOS, if
the automatic Mathlib cache step fails with a `__DATA_CONST` loader
error after populating `.lake/packages`, use:

```sh
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get \
  Mathlib.Algebra.Group.Basic Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Data.Finset.Prod Mathlib.Data.ZMod.Basic \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build
```

`CayleyForcing.lean` proves the progression identities and residue
obstructions, the discriminant and Pell identities, the packing
inequalities and large-prime threshold, the Cayley outside-fibre
product injection, and the quotient-codegree bound once a lifted
two-path is selected through each common neighbouring block.
It also checks the odd binary-cover parity sum, signed resonance
and triangular identities, rank-three and two-point-block
arithmetic obstructions, and the sparse-orbit inequality rearrangement.
`CodegreeOne` encodes the at-most-one-common-neighbour property;
the full finite group-action reductions and the external analytic
theorems are not formalized.
