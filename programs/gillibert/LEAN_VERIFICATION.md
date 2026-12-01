# Lean verification scope

Date: 2026-12-01. Toolchain used for this audit: Lean 4.33.1 with the
Mathlib build from `google-deepmind/formal-conjectures`.

## What passed

Every `.lean` file in this directory elaborated successfully. Most files
are standalone `import Mathlib` files. `DihedralTraversal.lean` and
`DihedralCertificates.lean` were checked after compiling their local
imports (`MixedGenerators.lean` and `ReflectionPairs.lean`) in dependency
order.

A source scan found no `sorry`, `axiom`, or `native_decide`. Printed axiom
audits on representative final theorems report only Lean/Mathlib's standard
`propext`, `Classical.choice`, and `Quot.sound` where those are used.

## What this does not mean

These files do **not** yet constitute a complete formal proof of the
graph-level theorem “every connected Cayley graph on a group of order `p³`
has a fair traversal”, still less the `p⁴` or `p⁵` theorems. They verify
the coordinate orderings, bijections, algebraic identities, mixing bounds,
rank inequalities, finite certificates, and graph-level dihedral arguments
explicitly named in the files. The paper's group-theoretic reductions,
Witte lift, Lazard correspondence, and census enumeration remain outside
Lean.

Public statements should therefore say **“Lean-verified components”** (or
name a specific theorem) rather than **“the prime-power theorem is
Lean-verified”**.
