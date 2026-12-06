# Coulangeon–Lazzarini two-shell counterexample check

This is a verification note about **Cinna Davis's public counterexample**, not a new result of this repository.
Source post: [X, 30 November 2026](https://x.com/1337isnot1337/status/2127465935946891575). Source proof and Lean repository: [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/coulangeon-lazzarini-two-shells), inspected at `fdcadba9e2d3bb31449c6b0f34ab299ad7bcf964`.

## Exact statement

Renaud Coulangeon and Giovanni Lazzarini, *Spherical designs and heights of Euclidean lattices*, Journal of Number Theory 141 (2014), 288–315, [author preprint §5.3, Conjecture 21](https://arxiv.org/pdf/1401.2891#page=15), ask:

> If the first two layers \(M_1(\Lambda)\) and \(M_2(\Lambda)\) of a lattice \(\Lambda\) are spherical 2-designs, then all the other layers are 2-designs; in particular \(\Lambda\) is fully critical for the height \(h\).

Here the layers are the nonempty positive-radius shells, ordered by increasing squared norm. The statement has no irreducibility or unimodularity hypothesis. Their Theorem 22 proves the implication in dimensions 2 through 6.

## The claimed witness

For dimension \(n=10\), let \(v=(0,1,1,\ldots,1)\in\mathbb Z^{10}\) and

\[
L=2\mathbb Z^{10}\cup (v+2\mathbb Z^{10}).
\]

This is the preimage of the two-element binary code \(\{0,\bar v\}\), hence a full-rank sublattice of \(\mathbb Z^{10}\). In the odd-tail coset, the first coordinate is even and the other nine are odd, so every vector has squared norm at least 9. In the even coset, squared norms are multiples of 4. Consequently the positive shell norms below 9 are only 4 and 8.

Exact shell shapes:

- norm squared 4: \(\pm2e_i\), 20 vectors;
- norm squared 8: vectors with exactly two coordinates in \(\{\pm2\}\) and the rest zero, \(4\binom{10}{2}=180\) vectors;
- norm squared 9: \((0,\epsilon_2,\ldots,\epsilon_{10})\) with every \(\epsilon_i\in\{\pm1\}\), \(2^9=512\) vectors.

The first two shells are invariant under independent sign changes and coordinate permutations. Sign symmetry makes their first and off-diagonal second moments zero; permutation symmetry equalizes the diagonal second moments. Therefore both are spherical 2-designs. In the third shell every vector has first coordinate zero, so its diagonal second moments are unequal and it is not a spherical 2-design. This refutes Conjecture 21 exactly as stated.

## Meaning of the three rows in the post

The post concatenates the unnormalized diagonal entries of \(\sum_{x\in X}xx^T\) for the first three shells:

```text
8   8   8   8   8   8   8   8   8   8
144 144 144 144 144 144 144 144 144 144
0   512 512 512 512 512 512 512 512 512
```

They match the spherical-design scaling:

- shell 1: \(20\cdot4/10=8\) in every coordinate;
- shell 2: \(180\cdot8/10=144\) in every coordinate;
- shell 3: a 2-design would require \(512\cdot9/10=460.8\) in every coordinate, impossible in integer arithmetic and visibly false because the actual first entry is zero.

All first moments and off-diagonal second moments vanish in these shells.

## Independent exact replay

`check_shells.py` enumerates integer vectors of the prescribed parities and squared norms, asserts the shell shapes above, and computes first and second moments in exact integer arithmetic. Output on 2026-12-06:

```text
norm^2 4: 20 vectors, diagonal [8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
norm^2 8: 180 vectors, diagonal [144, 144, 144, 144, 144, 144, 144, 144, 144, 144]
norm^2 9: 512 vectors, diagonal [0, 512, 512, 512, 512, 512, 512, 512, 512, 512]
no positive shell norms below 9 other than 4 and 8
```

Run:

```sh
python3 programs/coulangeon-lazzarini/check_shells.py
```

## Lean check

Davis's Lean formalization has two layers:

- [`Conjectures/CoulangeonLazzariniShells.lean`](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/CoulangeonLazzariniShells.lean) defines the integral parity lattice, finite shells and `IsDesign2`, then proves `conjecture_21_counterexample`: below norm 9 the nonempty positive shells are exactly those at 4 and 8, both are designs, and the norm-9 shell is nonempty and is not a design.
- [`Conjectures/CoulangeonLazzariniRealLattice.lean`](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/CoulangeonLazzariniRealLattice.lean) embeds the model as a full-rank \(\mathbb Z\)-lattice in real Euclidean space and proves `real_lattice_counterexample` for real-valued shell moments.

The statement matches the informal counterexample: it is not merely a finite moment calculation, because it also proves completeness of the low shell sequence and the exact failing shell shape. The finite enumeration is evidence but is not needed by the written proof.

Local replay here used Lean `leanprover/lean4:v4.35.0` and the Mathlib cache. `lake build Conjectures.CoulangeonLazzariniRealLattice` completed successfully (3381 jobs); the only diagnostics were Mathlib module-system import warnings in the upstream files. A direct local axiom audit printed exactly `[propext, Classical.choice, Quot.sound]` for both `real_lattice_counterexample` and `conjecture_21_counterexample`. The author's own target audit also records exit code 0 for both modules and the same standard axioms in the required declarations; see [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/lean-coulangeon-lazzarini-20261124/receipt.json).

Scope limits, also stated by the author: no least-dimension claim, no external refereeing claim, and the orthogonally indecomposable family and height-nonstationarity supplement are not fully covered by the Lean proof.

## Verdict

The claim in the post is correct as stated. The exact arithmetic replay reproduces every displayed number, the written parity-lattice argument accounts for all vectors in the relevant shells, and the Lean statement covers the real dimension-ten counterexample. This repository makes no priority or independent-discovery claim.

## Workflow lesson

The reusable workflow was: formulate the exact source statement; find a small parity-code lattice whose low shells are forced cubic shells; use symmetry rather than computation for the design property; enumerate a small shell census exactly; formalize both the integral shell argument and its real lattice interpretation; publish an audit with explicit scope limits. The same pattern fits other lattice/design claims better than a large unverified search.
