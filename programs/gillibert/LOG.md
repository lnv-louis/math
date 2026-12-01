# Research log

## 2026-11-30 — The cyclic-factor boundary

- G10 holds uniformly over generating sets exactly in Iwasawa groups.
  GAP finds 446 other group types through order 64; exact path
  certificates cover all 3909 connected generating-set orbits on
  the other group types through order 21.
- G11 proves fair traversal on `A₄) by mixing fair families on
  overlapping spanning subgraphs. An `A₄` matching rules out the
  exact G10 rank polytope even with undirected colors.
- Lean checks the prefix-saturation-to-convex-hull step.
  This does not resolve Left to Solve R1.H2, which is not restricted
  to Cayley graphs.

## 2026-11-30 — Cyclic coset factors

- G10 replaces a quotient group by a cyclic left-coset transversal.
  The exact directed profile polytope and fair traversal follow
  for groups with permutable subgroups, including abelian groups.
- Lean checks the permutable product and the cyclic block step.
  Exhaustive circulant tests through order ten match the rank bounds.
- Rank-feasible integer profiles need not be attained by a single
  directed path, already at order four.

## 2026-11-30 — Non-Cayley generalized Petersen graphs

- G9 reduces non-Cayley `GP(m,k)` (`k² ≡ −1`) to one Hamiltonian
  cycle with at least `(2m−1)/3` spokes, mixed with a one-spoke path.
- Random square switches found such cycles for every `31 ≤ m < 2000`;
  an independent checker rebuilds each cycle. No counterexample.
- Regular square patterns failed; a proof for all odd `m` remains open.

## 2026-11-30 — All dihedral rotation orders

- G8 proves fair traversal for every connected dihedral Cayley graph
  by mixing rotation-coset and reflection-coset paths. The key is
  that the internal profiles can absorb the joins; rotations only
  need special handling for the central involution.
- Exact search certified all 1,637 rotation-order-twelve cases outside
  G5/G6, including the 365 previously unresolved. It also closed the
  degree-at-most-five censuses at rotation orders sixteen and twenty.
- Keeping the original mixed-prefix cosets contiguous can force a
  color count below its uniform target even after replacing the inner
  paths. G8 uses different coset partitions instead.

## 2026-11-30 — Graph-level G4 and composite extensions

- Checked G4's fair family as actual Cayley-graph Hamiltonian walks in Lean,
  including prime order two and the stated composite mixing cases.
- Proved G5 and G6 on paper. Even rotation enlargements obstruct the
  exact nested coset construction, not the existence of fair families.
- Checked the residual small cases through rotation order ten using
  path sampling and exact integer orbit counts. Ran the bounded search
  on every order-twelve representative; some remain uncertified.

## 2026-11-30 — G4, mixed generators

- Row and zigzag paths balance unit rotations against reflections when
  the target reflection count is at most the zigzag count. G3 supplies
  a second profile when more reflection edges are needed.
- This covers all connected dihedral Cayley graphs of order twice a
  prime. The path templates and balance identities check in Lean.

## 2026-11-30 — G3, reflection pairs

- Unit-difference reflection pairs form Hamiltonian cycles. A compatible
  permutation gives an exact fair path multiset by single-edge deletions.
- This covers connected reflection-only dihedral Cayley graphs of order
  twice a prime. Lean checks the alternating order and deletion count.

## 2026-11-30 — G1, edge-orbit census

- Certified fair traversal for 959 connected census graphs of orders 2–19
  and 257 cubic census graphs through order 60.
- A bounded path sampler missed two cubic inputs; subtour cuts found seed
  paths whose integer combinations passed the exact checker.
- Checked the orbit-averaging identity in Lean. The finite census does
  not resolve the general conjecture or an open catalogued reduction.

## 2026-11-30 — G12, splitting reduction and larger census

- Proved in Lean that subgraphs covering each edge equally often mix
  their fair traversals.
- Certified all 112916 unsplit generating-set orbits on non-Iwasawa
  groups of orders 22–32, with none unresolved.
- Certified orbital graphs of non-regular minimal transitive groups
  through degree 30, which covers non-Cayley graphs through order 31.
- Splitting does not reduce minimal generating sets, so it gives no
  general argument for non-Iwasawa groups.

## 2026-12-01 — G13, census through order 47

- Certified all 64891 unsplit generating-set orbits on non-Iwasawa,
  non-dihedral groups of orders 33–47: every connected Cayley graph of
  order at most 47 is fair.
- Certified orbital graphs of minimal transitive groups (TransGrp 3.6)
  for degrees 33–46 except 40: every vertex-transitive graph of order at
  most 47 other than 32 or 40 is fair. No counterexample appeared.
- Mixing paths of randomly thinned subgraphs replaced searches that
  stalled on dense graphs with few edge orbits.

## 2026-12-01 — G14, the remaining orders 32 and 40

- Reduced unions of pair orbits by mixing their connected single-orbit
  deletions.
- Replayed exact fair-traversal certificates for all 7662 reduced
  representatives at order 32 and all 11317 at order 40.
- With G13, this covers every connected vertex-transitive graph of
  orders 2–47. Lean checks the mixing and orbit-balance lemmas, not the
  enumeration or the finite certificates.

## 2026-12-01 — G15, generalized dicyclic groups

- Proved fair traversal for every connected undirected Cayley graph
  on a generalized dicyclic group by mixing two coset-block families.
- Lean checks the cyclic stride factor, outside rank bound, and
  involution join bound. The census checker replays a two-path
  certificate for a mixed Cayley graph on `Q₁₆`.
- A mixed cyclic prefix can miss cosets even on cyclic-base dicyclic
  groups; the mixed construction uses paths on the coset indices.

## 2026-12-01 — G16, Cartesian products and central quotients

- Cartesian products preserve fair traversal for finite vertex-transitive
  factors. This gives nilpotent Cayley cases with separated generating
  sets, including Cartesian powers of the order-eight dihedral group.
- Every Hamiltonian cycle in the standard central quotient of the
  order-27 Heisenberg graph has zero voltage. The directed prefix rank
  bound is also unattainable upstairs, although the undirected graph
  has an explicit fair family.
- Lean checks the mixing weights and zero-voltage assertion; the
  census checker replays the fair family. Arbitrary nilpotent and
  p-group Cayley graphs remain open here.

## 2026-12-01 — G17, groups of prime-cube order

- Proved fair traversal for every connected Cayley graph on a group
  of order `p³`. In the Heisenberg case, cut and splice zero-voltage
  lifts into one Hamiltonian path.
- Used single-color deletions or mixed the spliced paths with
  abelian plane blocks. Lean verifies the path ordering and steps
  and the mixing inequalities.

## 2026-12-01 — G18, prime-four Heisenberg product

- Proved fair traversal for three-color Cayley graphs on `H_p × C_p`
  for odd primes. Lifted G17 paths through index-`p` subgroups and
  balanced the profiles with Lean-checked weights.
- A checked order-81 generating set has a unique essential color
  whose deletion leaves a nonabelian subgroup. The G17 abelian
  rank-polytope and spanning two-color ingredients do not extend
  directly.

## 2026-12-01 — G19, prime-fourth groups of class at most two

- Settled the G18 order-81 obstruction `{u, v, uv, a}` on `H_3 × C_3`
  with a 14-path fair traversal: mix the three G18 single-deletion
  families (`α = 0`, `β = 80/3`) with the G17 lift of `H_3` across
  cosets of `a` (`α = 2`, `β = 26`) at weights `(9, 9, 9, 10)`.
- Generalized to a `deletion_lift_mix` lemma and parabolic coset-lifting
  bijections on `ZMod p × ZMod p` and `ZMod (p²) × ZMod p`, proving
  fair traversal for all connected Cayley graphs on `H_p × C_p`,
  `H_p * C_{p²}`, and `(C_{p²} × C_p) ⋊ C_p` (and hence all 11
  prime-fourth groups of nilpotency class at most two, for every
  prime `p`).
- Lean (`PrimeFourthClassTwo.lean`) verifies the mixing lemmas,
  index bounds, three-sector simplex mixing, and both parabolic
  bijections; `test_prime_fourth_class_two.py` verifies the order-81
  certificate and all three non-modular groups at `p = 3, 5`. The
  four odd-prime maximal-class groups are outside its scope.

## 2026-12-01 — G20, prime-fourth groups of maximal class

- Sparse two-color Witte lifts and signed coset sweeps settle
  the maximal-class case for every prime, completing order `p⁴`.
- Lean checks the sweep arithmetic and the signed characteristic-five
  certificate, where a fixed sign sweep with positive joins fails.

## 2026-12-01 — G21, class-two prime-fifth groups

- Signed prefix lifts prove fair traversal in class at most two at
  order `p⁵`, and with cyclic commutator subgroup at any odd
  prime-power order. At rank-two defect, the fixed-displacement
  lift fails; varying endpoints at fixed profile repairs it.
- Lean checks the signed coset arithmetic and level control; Python
  replays the obstruction at order 243 and twisted rank-two lifts.

## 2026-12-01 — G22, higher-class prime-fifth groups

- Settled order 243 with 557 exact index-27 lift certificates.
  For every odd prime, covered all deletion indices except some
  nonnormal index-`p³` cases, and proved fairness for two
  rank-three class-three families with different central quotients.
- Lean checks the sparse bound, finite-difference drift and
  two-sweep arguments; GAP and Python check the order-243 census.

## 2026-12-01 — G23, further prime-fifth lifts

- A two-displacement central splice handles all core-free rank-three
  deletions. Two constructions cover the unrestricted-displacement
  and matching-exponent outside-line profiles.
- Lean checks the central drift and the matched-exponent row bijection;
  the Python tests replay both lifts and the positive basis sweep.

## 2026-12-01 — Checked paper draft of G17–G24

- [paper/pgroups.pdf](paper/pgroups.pdf) proves fair traversal for
  every Cayley graph of order `p³`, `p⁴`, `p⁵` in one argument.
  Orders `p³` and class-two `p⁴` now follow from G21 directly.
- Audit found no invalidating gap. Fixed: G24's `Z` is `γ₃`, not
  always the center (15 groups of order 243 show this); higher class
  at `p⁵` forces rank at most three; G23's coarse cycle closes; two
  citation slips in G17 and G19.
- [test_paper_sweeps.py](test_paper_sweeps.py) replays the general
  sweep lifts at primes up to 23, beyond Lean's characteristics 3–7.

## 2026-12-01 — G25, class-two prime-sixth (and prime-seventh) drift lifts

- Proved fair traversal for every connected undirected Cayley graph on
  a class-at-most-two odd `p`-group whenever every relative defect `W`
  is cyclic or `C_p²` ([PRIME_SIXTH_CLASS_TWO.md](PRIME_SIXTH_CLASS_TWO.md)).
  This settles all class-two groups of odd order `p⁶` (including the
  free class-two exponent-`p` group on three generators with `G' ≅ C_p³`)
  and arbitrary odd prime-power order with `|G'| ≤ p²`. Adding the
  elementary abelian `H ≅ W ≅ C_p³` steering step also settles all
  class-two groups of odd order `p⁷`.
- Key step: Property (E) on `H` already gives a basis `(e₁, e₂)` of
  `W ≅ C_p²` with `e₂ ± e₁ ∈ B(Δ(π))`; repeating the generalized coarse
  cycle `(X^(p-1) Y)^q` (`p` times) with `p`-flipped signs `σ_k` yields
  nonzero drift `Γ` and preserves Property (E).
- Lean (`PrimeSixthClassTwo.lean`) verifies the basis-pair extraction,
  generalized coarse-cycle bijection, naive `q = p²` non-closure
  obstruction, summation-by-parts drift identity, sign-flip existence,
  coset bijection, final-phase nonvanishing, and exponent bounds;
  `test_prime_sixth_class_two.py` replays full order-729 and order-15625
  Hamiltonian paths in the free class-two group plus general `q` and
  order-`p⁷` lifts. Open: `p = 2` at order 64, higher-class order `p⁶`,
  and non-elementary-abelian defects `W ≅ C_{p²} × C_p` (from order `p⁸`).

## 2026-12-01 — G26, order 64

- Fair traversal for all connected Cayley graphs on the 267 groups of
  order 64. Deletion mixing handles unequal color sizes; GAP and exact
  path certificates handle the nonnormal deletions.
- A square inside `D₈ × C₂` rules out relying solely on fixed-profile
  sweeps; the census checks full-graph certificates where needed.
- Lean checks the strict rate inequality and the mixing identity.
  For higher-class odd orders, finite differences cover the core-free
  index-`p²` lifts. The reduction leaves nonnormal inside subgroups of
  order `p²`, `p³`, or `p⁴` with nontrivial core.

## 2026-12-01 — G27, higher-class prime-sixth lifts

- Character-sensitive families at order `p⁴` and affine-line steering
  handle every index-`p²` deletion. Class-two core quotients also lift
  at larger index. A modified coarse cycle handles the unitriangular
  example where fixed-direction and short periodic sweeps fail.
- [Order-729 certificates and remaining gaps](PRIME_SIXTH_HIGHER_CLASS.md);
  Lean checks the key identities, not the GAP census or group reductions.

## 2026-12-01 — G28, portable order-729 certificates, 358 of 360

- For 358 of the 360 higher-class groups of order 729 every exported
  row is covered by an applicable G27 rule or by replayed sweeps. A
  deeper search adds 67 groups to G27's 153; periodic words `u u u …`
  with blocks of length 1, 3 or 9 add 138 more.
  `SmallGroup(729, 41)` and `SmallGroup(729, 88)` stay open, not
  refuted: five index-81 profiles with two endpoints have no word.
- The G27 certificate file is positional and does not replay across
  GAP sessions, because the export depends on GAP's random state.
  [Self-contained records](PRIME_SIXTH_HIGHER_CLASS.md#g28--portable-order-729-certificates-358-of-360)
  replace it, with two independent replay checkers and a GAP-free row
  completeness check. A deleted row is caught only by the latter.
- Fairness of these groups is conditional on G27's unformalized index-p² and class-two-quotient arguments and G26's order-p deletion; SmallGroup ids and the 360-group inventory rest on GAP.

## 2026-12-01 — G29, the last two order-729 groups

- Words were found for the five index-81 two-endpoint profiles left
  open at G28: three in `SmallGroup(729, 88)` by depth-first search
  restarted with random move orders, two in `SmallGroup(729, 41)` by
  reusing the word of the third endpoint set of the same pair with the
  endpoint indices swapped. Each word is replayed on its own profile.
- Every exported row is covered by an applicable G27 rule or by replayed
  sweeps for all 360 higher-class groups.
  [The bundle](PRIME_SIXTH_HIGHER_CLASS.md#g29--the-last-two-order-729-groups-360-of-360)
  now has 360 records; the 358 of G28 are byte-identical. The three
  checkers are unchanged.
- Sixty-two groups rest on the G27 rules alone, and nothing here is
  formalized in Lean. No search was exhaustive and no profile was ever
  shown to have no word.
- Fairness of these groups is conditional on G27's unformalized index-p² and class-two-quotient arguments and G26's order-p deletion; SmallGroup ids and the 360-group inventory rest on GAP.
