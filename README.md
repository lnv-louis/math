# Fair traversals of Cayley graphs of odd p-groups of class at most two and of order p^4

A Lean 4 project, laid out for the [Palomar registry](https://palomar-registry.org), proving a
partial result on the **Fair Traversal Conjecture** of Luc Gillibert (note with GPT 6 Astra dated
17 November 2026): every connected vertex-transitive graph has a nonempty finite multiset of
Hamiltonian paths in which every edge occurs equally often. **The conjecture is open and is not
claimed here.**

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lean module system.

## What is proved

Let `p` be an odd prime, `G` a finite group and `S` a generating set of `G`. Mathlib's Cayley graph
`SimpleGraph.mulCayley S` has vertex set `G`, and `u`, `v` are adjacent when `u ≠ v` and `u * g = v`
or `v * g = u` for some `g ∈ S`. A *fair traversal* of a graph is a family of `r > 0` Hamiltonian
paths such that every edge lies on exactly `k > 0` of them.

1. If `G` is a `p`-group whose commutator subgroup is central (nilpotency class at most two) and
   cyclic, then the Cayley graph of `G` on `S` has a fair traversal.
2. If `G` has order `p^3`, then the Cayley graph of `G` on `S` has a fair traversal.
3. If `G` has order `p^4` and its commutator subgroup is central, then the Cayley graph of `G` on
   `S` has a fair traversal.
4. If `G` has order `p^4`, then the Cayley graph of `G` on `S` has a fair traversal.

Statements 2 and 3 are special cases of 1: such groups have class at most two and a commutator
subgroup of order at most `p` (`FairTraversal/SmallOrder.lean`). Statement 4 contains 3; its new
part is the groups of order `p^4` and class three (maximal class).

In Lean (`Challenge.lean`, with `sorry`; the proofs are in `Solution.lean`):

```lean
theorem fair_traversal_classTwo_cyclicCommutator {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hG : IsPGroup p G)
    (hclass : commutator G ≤ Subgroup.center G) (hcyc : IsCyclic (commutator G))
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S)

theorem fair_traversal_card_prime_cube {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ 3)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S)

theorem fair_traversal_card_prime_pow_four_classTwo {G : Type} [Group G] [Fintype G]
    [DecidableEq G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ 4)
    (hclass : commutator G ≤ Subgroup.center G)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S)

theorem fair_traversal_card_prime_pow_four {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ 4)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    HasFairTraversal (mulCayley S)
```

`HasFairTraversal` is the definition of Kao's Palomar entry (see Credit): there are `r > 0` walks
`P i`, each Hamiltonian, and `k > 0` such that every edge of the graph is an edge of exactly `k`
of the `P i`. `Check.lean` restates the four theorems with this written out.

Remarks on the statements.

- `S` is an arbitrary set: it need not be inverse-closed and may contain `1`. `mulCayley S` is the
  usual undirected Cayley graph on `(S ∪ S⁻¹) \ {1}`, and `Subgroup.closure S = ⊤` says it is
  connected.
- The hypotheses of statement 1 do not exclude abelian or trivial `G`. For connected Cayley graphs of
  finite abelian groups a fair traversal was already proved in Lean by Kao. For the trivial group the graph has one vertex and no edge.
- The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. There is no
  `native_decide` and no `sorry` outside `Challenge.lean`.

## Not claimed / not in Lean

- The Fair Traversal Conjecture itself, for all connected vertex-transitive graphs.
- `p = 2`.
- Class-two `p`-groups whose commutator subgroup is not cyclic.
- Groups of nilpotency class three or more, except those of order `p^4`. The theorems say nothing
  in general about order `p^5`.
- Vertex-transitive graphs that are not Cayley graphs.
- The other results of the draft paper cited below (its Theorem 3.1 for non-cyclic commutator
  subgroup and order at most `p^5`, and its main theorem for order `p^5`
  and for `p = 2`). Those are paper proofs with computer checks and are not part of this
  repository.
- Novelty or priority. See the next section.

## Credit and prior work

- **The conjecture**: L. Gillibert and GPT 6 Astra, *The Fair Traversal Conjecture*, note dated
  17 November 2026,
  <https://github.com/Gillibert/ConjecturesGillibert/blob/main/fair_traversal_conjecture.tex>.
- **Definitions and earlier Lean results**: Ming-Chih Kao, Palomar entry
  [PALOMAR-2026-11-28-000040](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000040),
  repository `koolkao/left-to-solve-palomar`, path `palomar/gillibert-fair-traversal`. It proves
  fair traversals in Lean for connected Cayley graphs of finite abelian groups, Cartesian
  products, dihedral, dicyclic and related groups, and families of generalized Petersen graphs.
  The definitions `IsFairFamily` and `HasFairTraversal` in `Challenge.lean` and
  `FairTraversal/Defs.lean` are copied verbatim from its `Challenge.lean` at commit
  `1f63617cfa38f5b7188862cfabc0f6f6118f9733` (Copyright 2026 Ming-Chih Kao, Apache-2.0; see
  `NOTICE`). No proof from that entry is used.
- **Order `p^3`, earlier paper proof**: 555tery,
  [research log 3](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7272955346),
  30 Nov 2026 08:28 UTC: a paper proof that every connected Cayley graph of a group of order `p^3`
  is fair, for every prime `p`. This predates the present work, so statement 2 is not new as a
  mathematical claim; it is proved here independently, by a different construction, for odd `p`.
  The same log names class-two groups with cyclic commutator subgroup as a next step.
- **A subfamily of statement 1, earlier paper proof**: 555tery,
  [research log 5](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7273194789),
  30 Nov 2026 08:40 UTC: nonabelian groups of exponent `p` with commutator subgroup of order `p`,
  `p ≥ 5`.
- **The paper proof formalized here**: the draft *Fair traversals of Cayley graphs of order `p^3`,
  `p^4` and `p^5`*,
  <https://github.com/lnv-louis/math/blob/main/programs/gillibert/paper/pgroups.pdf>, Theorem 3.1
  (cyclic case), Corollary 3.2 and Theorem 4.1 (odd `p`); first public on 1 Dec 2026 (the order-`p^4`
  maximal-class argument at commit time 04:33 UTC, the class-two argument at 04:41 UTC, the draft at
  05:57 UTC). It is unrefereed.
- **Later paper claims that would contain statement 1**: 555tery, research logs
  [11](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7312108341) and
  [13](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7312352942), 1 Dec 2026
  13:06 and 13:15 UTC, posted with credit to the draft above: paper arguments for all odd
  `p`-groups of class at most two, with no condition on the commutator subgroup. They are not
  Lean-verified, have not been checked by the authors of this repository, and are not used here.
  The Lean proof of statement 1 was completed at 13:49 UTC the same day, and that of statement 4 at
  15:53 UTC.
- **Lean priority**: in searches dated 2026-12-01 (GitHub, the Palomar registry, Left to Solve, and
  the repositories above) no earlier public Lean proof of the order-`p^3` case or of the class-two
  family of statement 1 was found. This records what was not found. It is not a priority claim.

## How the Lean proof goes

Paths are handled as lists of group elements (`FairTraversal/Paths.lean`) and converted to walks at
the end (`FairTraversal/Cayley.lean`).

1. *Averaging* (`Averaging.lean`). A rationally weighted family of Hamiltonian lists in which every
   generator has the same weighted number of steps gives a fair traversal, by taking all left
   translates and clearing denominators.
2. *Prefix criterion* (`Prefix.lean`, `ProfileConvexHull.lean`, `RatWeights.lean`). For a group of
   odd order, if every ordering of generators has a *prefix-saturating* Hamiltonian list (for each
   prefix of the ordering, the number of steps labelled by the prefix is the maximum possible),
   then such a weighted family exists. This is a summation-by-parts and convex-hull argument, with
   Carathéodory's theorem to get rational weights.
3. *Recursion* (`ClassTwo/Main.lean`, `ClassTwo/Enlarge.lean`). Prefix-saturating lists are built
   by induction on the ordering, adding one generator `c` at a time and passing from the subgroup
   `H` to `K = ⟨H, c⟩`. The induction also carries an endpoint property (E): every nonzero additive
   functional on `H` is nonzero at the endpoint of some prefix-saturating list.
4. *Lift* (`BlockLift.lean`, `ClassTwo/CyclicDefect.lean`, `ClassTwo/Functional.lean`,
   `ClassTwo/Transversal.lean`, `ClassTwo/Sweep.lean`). The list for `K` runs a copy of the list
   for `H`, or its reverse, in each left coset of `H`, joined by steps `c` or `c⁻¹`. Property (E)
   gives an endpoint `δ ∈ H` such that `⁅c, δ⁆` generates `⁅K, K⁆` modulo `H`. The two possible
   transitions `δ * c` and `δ⁻¹ * c⁻¹` commute and generate an abelian subgroup `M` with
   `M * H = K`. A fixed word in two commuting elements `x`, `y`, namely
   `(x^(m-1) y)^(b-1) x^(m-1)`, has partial products in pairwise distinct left cosets of `H`, which
   gives the order in which the cosets are visited.

5. *Order `p^4`* (`PrimeFourth/Main.lean`). Class at most two follows from 1. Otherwise the proof
   uses deletion mixing (`Deletion.lean`): delete one generator `c`, take fair mixtures on
   `H = ⟨S \ {c}⟩`, and lift them. A normal `H` lifts by block lifts; `|H| = p` uses directed coset
   cycles in `p`-groups (`PGroup/CosetCycle.lean`, `PGroup/OrderP.lean`); the remaining case, `H` of
   order `p^2` and not normal, uses the structure of maximal-class groups of order `p^4`
   (`PrimeFourth/Structure.lean`) and signed sweep lifts (`PrimeFourth/SweepWord.lean`,
   `SweepLabel.lean`, `IndexSq.lean`), with one fixed 24-letter word at `p = 5` checked by `decide`.

Step 4 is where the Lean proof differs from the paper. The paper proves its Lemma 3.3 in a quotient
group of `K` with explicit coordinates; the Lean proof does not form that quotient group or use
coordinates, and works with the subgroup `M` and left cosets of `H` inside `K` instead.

## Files

| File | Lines | Content |
| --- | ---: | --- |
| `Challenge.lean` | 96 | the four statements (with `sorry`) and the two definitions; imports only Mathlib |
| `Solution.lean` | 59 | the four theorems, proved from `FairTraversal/` |
| `Check.lean` | 98 | independent restatement with definitions written out; `#print axioms` |
| `FairTraversal.lean` | 36 | root of the proof development |
| `FairTraversal/Defs.lean` | 38 | the two definitions, as in `Challenge.lean` |
| `FairTraversal/Paths.lean` | 406 | Hamiltonian lists, label counts, prefix-saturating lists, property (E) |
| `FairTraversal/Cayley.lean` | 176 | lists to walks of `mulCayley S`; translates |
| `FairTraversal/Averaging.lean` | 126 | averaging lemma (paper, Lemma 2.1) |
| `FairTraversal/RatWeights.lean` | 89 | rational convex combinations |
| `FairTraversal/ProfileConvexHull.lean` | 125 | prefix-saturating profiles and the convex hull |
| `FairTraversal/Prefix.lean` | 437 | prefix criterion (paper, Proposition 2.3) |
| `FairTraversal/BlockLift.lean` | 537 | coset block lifts (paper, Section 2.3) |
| `FairTraversal/Transport.lean` | 78 | transport along injective homomorphisms |
| `FairTraversal/ClassTwo/Commutator.lean` | 163 | commutator identities in class at most two |
| `FairTraversal/ClassTwo/Sweep.lean` | 236 | the two-translation sweep |
| `FairTraversal/ClassTwo/Transversal.lean` | 169 | the transitions generate a transversal subgroup |
| `FairTraversal/ClassTwo/Functional.lean` | 188 | the functional detecting generators of the defect |
| `FairTraversal/ClassTwo/CyclicDefect.lean` | 48 | the cyclic-defect lift (paper, Lemma 3.3) |
| `FairTraversal/ClassTwo/Enlarge.lean` | 177 | one enlargement of the recursion (paper, Lemma 3.5) |
| `FairTraversal/ClassTwo/Main.lean` | 45 | the class-two theorem (paper, Theorem 3.1, cyclic case) |
| `FairTraversal/SmallOrder.lean` | 212 | orders `p^3` and `p^4` (paper, Corollary 3.2) |
| `FairTraversal/Deletion.lean` | 644 | deletion mixing (paper, Proposition 2.9) |
| `FairTraversal/PGroup/CosetCycle.lean` | 779 | directed coset cycles in p-groups |
| `FairTraversal/PGroup/OrderP.lean` | 322 | deleting a generator of order-p span |
| `FairTraversal/PrimeFourth/Structure.lean` | 409 | structure of maximal-class groups of order p^4 |
| `FairTraversal/PrimeFourth/Small.lean` | 99 | small cases at order p^4 |
| `FairTraversal/PrimeFourth/SweepWord.lean` | 871 | signed sweep words; the p = 5 word |
| `FairTraversal/PrimeFourth/SweepLabel.lean` | 350 | label counts of sweep lifts |
| `FairTraversal/PrimeFourth/IndexSq.lean` | 135 | non-normal deletions of order p^2 |
| `FairTraversal/PrimeFourth/Main.lean` | 77 | the order-p^4 theorem |
| `comparator.json` | | Comparator configuration: the four theorem names, the three standard axioms |
| `formalization.yaml` | | Palomar metadata (formalization.yaml v0.4) |
| `BUILD-LOG.txt` | | output of a clean build and of `#print axioms` |
| `.github/workflows/palomar-preflight.yml` | | calls Palomar's reusable mechanical verification workflow |

"The paper" in the module docstrings is the draft cited above.

## Build and check

```text
lake exe cache get      # Mathlib build cache
lake build              # Challenge, Solution and Check
```

`lake build` reports four `declaration uses sorry` warnings, all in `Challenge.lean`, where they
are deliberate. `Check.lean` ends with `#print axioms` for the four theorems of `Solution.lean`,
so the build prints

```text
'FairTraversal.fair_traversal_classTwo_cyclicCommutator' depends on axioms: [propext, Classical.choice, Quot.sound]
'FairTraversal.fair_traversal_card_prime_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'FairTraversal.fair_traversal_card_prime_pow_four_classTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'FairTraversal.fair_traversal_card_prime_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To print the axioms without building `Check`:

```text
printf 'module\nimport Solution\n#print axioms FairTraversal.fair_traversal_card_prime_cube\n' | lake env lean --stdin
```

`BUILD-LOG.txt` is the output of such a build, with the project's build directory removed first
(`lake clean GillibertPrimePower`) and Mathlib taken from its prebuilt cache.

Comparator, as Palomar runs it:

```text
lake comparator --config comparator.json     # needs bwrap, so Linux
```

This was **not** run for `BUILD-LOG.txt`: the build machine was macOS, where `bwrap` is not
available. The workflow `.github/workflows/palomar-preflight.yml` runs Palomar's complete
mechanical verification (Comparator, Lean kernel, NanoDa) on GitHub Actions when it is dispatched
or when the branch `palomar/gillibert-prime-fourth` is pushed. It passed on 1 Dec 2026 for commit
`52b7ee8`; the Lean proofs are unchanged since then.

## Authorship and process

The paper proof was written by Devin agents (Cognition, in Fusion mode). The Lean statements and
proofs and the metadata were written by Claude agents (Anthropic, in Claude Code). Both worked under the direction of the human owner of this repository, who is
responsible for it. No review independent of that process has been performed: no human
mathematician has refereed the paper proof or audited the Lean statements. Details are in
`formalization.yaml` (`automation`, `review`).

## Licence

Apache-2.0 (`LICENSE`), with the attributions in `NOTICE`.

## Submitting

Submissions to Palomar go through <https://submit.palomar-registry.org/>: this repository at a
full commit SHA, Comparator path `comparator.json`.
