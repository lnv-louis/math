# Nearby open problems for the same shell-search method

This is a scouting list, not a novelty audit. “Open” below means open in the cited source or not found resolved in a quick 2026-12-06 scan; each item needs a fresh literature check before work. Only the first item is a direct leftover of the refuted conjecture. The others are adjacent lattice/design questions where exact shell enumeration, parity-code constructions, theta-series constraints, or small-dimensional classifications can plausibly attack them.

| Target | Exact question | Why the same method applies |
|---|---|---|
| Least dimension of failure | Coulangeon–Lazzarini prove the two-shell implication in dimensions 2–6, while the verified counterexample is in dimension 10. Is there a counterexample in dimension 7, 8 or 9? | Directly amenable to enumeration of low-dimensional lattices, parity codes and shell moments. A negative answer in one of these dimensions would sharpen Theorem 22; a positive answer would improve the witness. |
| Criticality versus fully critical lattices | §5.1 of Coulangeon–Lazzarini asks whether having a spherical 2-design on every layer is necessary for a lattice to be critical for the height. Their Theorem 1 proves only sufficiency. | Search for height-critical lattices whose shell moments fail, or prove extra constraints on shell moments from criticality. Exact shell data are the object of the question. |
| Location of height minima | The same section asks, if the design condition is not necessary, whether the minimum of the height is nevertheless attained among fully critical lattices. It is true for the known minimizers in dimensions 2 and 3, and \(D_4\) is a strict local minimum in dimension 4. | Combine candidate generation by design shells with deformation/height tests. The counterexample paper’s trace-free theta deformation method is directly relevant. |
| Type of a fully critical point | §5.2 notes that Theorem 1 does not decide whether a fully critical lattice is a local minimum, local maximum or saddle point of the height. | The same diagonal/trace-free deformation and theta-derivative calculations can test individual fully critical candidates. |
| Classification of fully critical lattices | Coulangeon–Lazzarini ask: in a given dimension, which lattices hold a spherical 2-design on every layer? Their tables cover small dimensions and examples in dimension 7; no general classification is known. | Shell enumeration plus theta functions with spherical coefficients is precisely the source paper’s method. Strongly eutactic catalogues in dimensions 7–8 are a bounded first hunting ground. |
| Martinet’s design-level conjecture | Martinet’s *Some problems in the theory of Euclidean lattices*, Conjecture 4.11, predicts that the highest level of a spherical design formed by the minimal vectors of an \(n\)-dimensional lattice is one of \(1,3,5,7,11\), with level 11 only for unimodular lattices in dimension \(n\equiv0\pmod{24}\). | This concerns higher-degree moments of one distinguished shell rather than all shells. The same exact moment computations and lattice catalogues apply, though the modular-form input is stronger. |
| Strongly perfect lattice problems | Martinet’s Problem 4.10 asks whether there are further strongly perfect lattices in dimensions up to 23 and asks for a description of integral strongly perfect lattices of minimum 4 or 5. Strongly perfect means the minimal vectors form a spherical 5-design. | These are classification/search problems for high-order design shells. They are harder than the 2-design shell test but share the same computational core. |

## Suggested order

1. **Dimensions 7–9.** This is the sharpest and most directly connected question. Start with parity-code and root-lattice-derived families before attempting a general lattice census.
2. **Dimension-7/8 fully critical census.** Reuse published strongly eutactic catalogues and exact shell enumeration; compare against the source paper’s tables before claiming anything new.
3. **Critical-point type tests.** Implement the theta-deformation calculation for known fully critical examples. This is more analytic but has concrete finite checks at each lattice.
4. **Martinet-level problems.** Treat as a later, harder direction: they need higher-degree spherical-design machinery and a serious prior-art audit.

## Search-method template

A useful attack unit is:

1. fix a lattice family or a binary/ternary code construction;
2. enumerate shells exactly by squared norm;
3. compute first and second moments symbolically or in exact integer arithmetic;
4. use sign/permutation symmetry to prove design shells and support inequalities to prove failure shells;
5. use theta series only after the finite shell behavior is understood;
6. record the exact trust base and a replay script.
