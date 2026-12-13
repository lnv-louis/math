# Cayley graphs on groups with central commutator subgroup Z2 × Z2

Paper: [paper/v4central.pdf](paper/v4central.pdf). Full proof with changelog: [PROOF.md](PROOF.md).

**Theorem A.** Let G be a finite group with G' ≅ Z2 × Z2 and G' ≤ Z(G). Then every connected Cayley graph on G has a Hamiltonian cycle.

**Status.**
- Proved on paper, not in Lean.
- Rechecked by two non-author AI agent rounds, both PASS-WITH-FIXES with no blockers. All fixes are applied ([REVIEWS.md](REVIEWS.md)).
- The construction was run in GAP on groups of orders 32 to 7776, with no failures ([TESTS.md](TESTS.md)). These runs check the construction; they are not part of the proof.
- Uses Ghaderpour–Morris (arXiv:1111.6216) Prop 6.2 and Lem 2.5 for the base cycle when the base has at least 3 generators.
- Not claimed: the case G' ≅ Z2 × Z2 non-central (see GRAVEYARD V5), or |G'| = 4 in general.

## Context

The conjecture that every connected Cayley graph with at least 3 vertices is Hamiltonian is open. Known theorems by commutator subgroup:
- |G'| prime (Marušič 1983; Durnberger 1983);
- G' cyclic of prime-power order (Keating–Witte 1985);
- |G'| = 2p (Morris, arXiv:1703.06377);
- G nilpotent with G' cyclic (Ghaderpour–Morris, arXiv:1111.6216).

G' ≅ Z2 × Z2 is not cyclic, so none of these apply. Two special cases of Theorem A were known before: 2-groups (Witte 1986) and orders 32p (Morris–Wilk, arXiv:1805.00149). We could not find the general statement in the literature ([NOVELTY.md](NOVELTY.md), confidence 0.87).

## Proof in one paragraph

G is nilpotent, so G = P × A with A abelian of odd order, and the commutator map is an alternating bilinear form on P/Φ(P) with values in G'. Fix z ∈ G' ∖ {e} and work in Q = G/⟨z⟩, where |Q'| = 2. Take a base cycle on a subset B of the generators: Lemma 3.1 (an explicit comb) if |B| = 2, otherwise Ghaderpour–Morris. Then add the other generators one level at a time with a signed-translate ladder (Lemma 3.4). Each link changes the voltage by [c, t] ∈ {e, z}, so the parity of the type-1 links decides whether the voltage is z. If the final voltage is z, the Factor Group Lemma lifts the cycle to G. Theorem B does this with one level whenever S is not "tight". For tight S, a linear-algebra lemma on anticommuting vectors (Lemma 5.2) finds z and B for which some level has even index (Prop 5.1). Tight S first occurs at order 2592.

## Files

- `PROOF.md`: the proof, the cited statements and the changelog.
- `TESTS.md`, `tests/`: GAP and Python checks. `tests/p3/` is the tight case end to end at orders 2592 and 7776.
- `REVIEWS.md`: findings from both recheck rounds and how each was fixed.
- `NOVELTY.md`: literature search, closest works, what is not verified.
- `GRAVEYARD.md`: dead ends, including the non-central case.
