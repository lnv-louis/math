# K235Full.lean

This is one self-contained Lean 4 file with Mathlib. It proves Theorem 6 of `../SHELL.md` (`K235.k235`) and its core-free corollary (`K235.k235_subcase`). There is no `sorry`.

## Pins

| Item | Value |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Host project | google-deepmind/formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (its `lean-toolchain` and `lake-manifest.json` give the two pins above) |

The file imports only Mathlib. Any Lake project with the same Lean and Mathlib pins can host it. We used the formal-conjectures checkout.

## Build

```sh
git clone https://github.com/google-deepmind/formal-conjectures
cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
# build or fetch Mathlib first (for example `lake exe cache get`)
lake env lean /path/to/K235Full.lean
```

Expected output, with the file paths shortened (about 22 s of CPU time once Mathlib is built):

```
K235Full.lean:3526:59: warning: `Set.diff_subset` has been deprecated: Use `Set.sdiff_subset` instead
K235Full.lean:3533:19: warning: `Set.mem_diff` has been deprecated: Use `Set.mem_sdiff` instead
K235Full.lean:3538:28: warning: `Set.mem_diff` has been deprecated: Use `Set.mem_sdiff` instead
K235Full.lean:3565:56: warning: `Set.union_diff_cancel` has been deprecated: Use `Set.union_sdiff_cancel` instead
'K235.k235' depends on axioms: [propext, Classical.choice, Quot.sound]
'K235.k235_subcase' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The output has no errors and no `sorry`. The four warnings are deprecation notices only. The last two lines come from the `#print axioms` commands at the end of the file. They list only the three standard axioms of Lean and Mathlib.

## The covering structure matches upstream

`Erdos274.Group.ExactCovering` in this file (from Menon's `Defs.lean`) matches the upstream definition field for field: the same names, types and order. The upstream definition is in `FormalConjectures/ErdosProblems/274.lean`, inside `namespace Erdos274`, at the commit above.

| Field | Type |
|---|---|
| `parts` | `ι → Subgroup G` |
| `reps` | `ι → G` |
| `nonempty` | `∀ i, (parts i : Set G).Nonempty` |
| `disjoint` | `(Set.univ (α := ι)).PairwiseDisjoint fun i ↦ reps i • (parts i : Set G)` |
| `covers` | `⋃ i, reps i • (parts i : Set G) = Set.univ` |

Both have the parameters `(G : Type*) [Group G] (ι : Type*) [Fintype ι]`. Only the docstrings differ. Upstream writes `fun (i : ι) ↦`, which elaborates to the same term. A theorem about this structure is therefore a theorem about the upstream one.

## The main statements

```lean
theorem K235.k235 (G : Type) [Group G] [Fintype G] (F : Subgroup G) [F.Normal]
    (hQ : Group.IsSolvable (G ⧸ F))
    (hF : ∀ H : Subgroup G, ¬ F ≤ H → ClassOK (H.relIndex F))
    (h235 : (Nat.card G).primeFactors ⊆ {2, 3, 5})
    {κ : Type} [Fintype κ] (P : Group.ExactCovering G κ)
    (hdist : ∀ i j, i ≠ j → (P.parts i).index ≠ (P.parts j).index) :
    ∀ i, F ≤ P.parts i

theorem K235.k235_subcase (G : Type) [Group G] [Fintype G] (hG : ¬ Group.IsSolvable G) {k : ℕ}
    (P : Group.ExactCovering G (Fin k))
    (hcore : (⨅ i : Fin k, (P.parts i).normalCore) = ⊥)
    (F : Subgroup G) [F.Normal] (hQ : Group.IsSolvable (G ⧸ F))
    (hF : ∀ H : Subgroup G, ¬ F ≤ H → ClassOK (H.relIndex F))
    (h235 : (Nat.card G).primeFactors ⊆ {2, 3, 5}) :
    ∃ i j : Fin k, i ≠ j ∧ (P.parts i).index = (P.parts j).index
```

Here `ClassOK n` means `n = 5 ∨ 6 ∣ n ∨ 10 ∣ n ∨ 15 ∣ n`, and `H.relIndex F = [F : H ⊓ F]`. `SHELL.md` shows that `hF` is equivalent to condition (*).

## Provenance

The file header and `NOTICE` describe which parts are Murali Menon's code (Apache-2.0), which parts are adapted from it, and which parts are new. The Apache License 2.0 text is in `LICENSE`.

## MixedFull.lean

`MixedFull.lean` contains `K235Full.lean` verbatim (namespaces `ShellCore`, `K235`, and the credited Menon library) plus namespace `Mixed`: Lemma H (Harris on the divisor lattice), Lemma S (Sun, count form), Theorems 9′, 10 and 11 of [../MIXED.md](../MIXED.md), and the A5 instances `Mixed.a5_mixed` for [G : F] ∈ {14, 21, 28, 42}. Build it the same way:

```sh
lake env lean /path/to/MixedFull.lean
```

`#print axioms` for every headline theorem (`Mixed.mixed_product`, `Mixed.mixed_crit`, `Mixed.a5_mixed`, …) gives `propext`, `Classical.choice` and `Quot.sound` only. Four finite rational checks use `decide +kernel` (kernel reduction, no extra axiom). Not formalized: Lemma 12 and the LP certificates for r₀ > 6.

## ShellGen.lean

Lines 6–4968 are `MixedFull.lean` verbatim; namespace `ShellGen` adds Theorem S of [../CORES.md](../CORES.md) (`ShellGen.shell_general`, `ShellGen.shell_single`). Same build command; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only. No row of the table is instantiated in Lean.
