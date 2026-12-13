# Tests for PROOF.md (central G' ≅ Z2 × Z2)

Tools: GAP 4, python3. Scripts are in tests/. Code is in this folder:
- `construct.g`: cycles in Q = G/N, connected sum, Ladder (Lemma 3.4), comb (Lemma 3.1), Hamiltonicity and Factor Group Lemma lift checks.
- `driver.g`: the pure Q-level chain (comb base, then one level per generator) with a plan search.
- `twotier.g`: the construction of Theorem B (base cycle on S∖{c}, then one outer level), including the case selection of §4.
- `planexist.py`, `hardclass.py`: abstract (V, β) plan search and the tight-case recipe.

Every GAP run checks end to end:
- C is a Hamiltonian cycle in Cay(Q; S);
- the voltage equals z exactly;
- the word repeated twice is a Hamiltonian cycle in Cay(G; S), checked vertex by vertex in G.

## 1. Groups

Groups with G' ≅ V4 and G' ≤ Z(G), from the GAP library:

| order | ids |
|---|---|
| 16, 48 | none |
| 32 | 27–35 (9 groups) |
| 64 | 66 groups |
| 96 | 167–175 |
| 160 | 181–189 |
| 480 | 925–933 |

## 2. Done

| run | groups | sets | construction | result |
|---|---|---|---|---|
| A | order 96, ids 167–175 | 25 random irredundant S each (225) | driver.g (comb base + levels) | 225/225 OK |
| B | P32 × C15 (480) and P32 × C3² (288), P = SmallGroup(32, 27..35) | 8 random S each (144) | driver.g | 144/144 OK |
| C | order 32, ids 27, 30, 33 | 3 random S each (9) | twotier.g (Theorem B construction) | 9/9 OK (|B| = 2, r = 2) |
| D | order 64, ids 202, 215, 230, 245 | 2 random S each (8), |S| = 4 | twotier.g | 8/8 OK (|B| = 3, r = 2) |
| E | abstract tight (V, β, S), d ≤ 5, |S| ≤ 8 | 568 | `lemma52.py`: proof of Lemma 5.2 executed literally, then Prop 5.1 conditions 1–3 asserted | 568/568 OK. Branch (i) 566, branch k = d+1 2, branch k = d never reached (as the proof says). |

In run C, all three branches of §4 Step 2 occurred:
- P-essential with a commuting partner;
- P-essential without a commuting partner (Even);
- the "d-variant" (B pairwise commuting).

Not yet exercised by twotier.g:
- r ≥ 3;
- the (Free) branch with odd r.

The ladder mechanics for both (alternating edge sequences, odd r) are exercised by driver.g in runs A and B, where odd and even indices occur.

The comb voltage ΠD = [a, b] (Lemma 3.1(2)) and the connected-sum formula (Lemma 3.3) are checked implicitly in every run: the code raises an error if the final voltage differs from z.

Abstract checks (no group, only (V, β, S)):
- `planexist.py`: 3431 random configurations, d ∈ {3, 4}, |S| ≤ 6. A level plan always exists.
- `hardclass.py`: 1987 random tight configurations, d ≤ 5, |S| ≤ 7. The plan and the Lemma 5.2 recipe always exist.
- `stats.py`: tight configurations, d ≤ 6, |S| ≤ 8. Some z always has a z-graph with at most 2 components.
- `col.py`, brute force over all 3-colourings of K_n:
  - n ≤ 5: some colour always has ≤ 2 components.
  - n = 6, 7: false for general colourings. So Lemma 5.2 must use bilinearity, and it does.

Killed: `greedy.py` (targeted large pairwise-noncommuting search). It was stopped by the lead because of machine load and gave no output. It is superseded by the proof of Lemma 5.2.

## 2b. Done 2026-12-13 (p3/RESULTS.md, agent v4-p3)

| run | groups | sets | result |
|---|---|---|---|
| P3 | SmallGroup(32, 27..35) × C3^4 (order 2592) | 6 tight S each × 3 choices of z (162) | 162/162 OK. Every case: k = 2 components, |B| = 2, levels m = 6 then m = 3. |
| P3+ | SmallGroup(32, 27..35) × C3^5 (order 7776), 5-element tight S | 54 | 54/54 OK. |B| = 3 bases need a Warnsdorff restart search (FindDW); twotier.g FindD (plain DFS) fails at |K/G'| = 108. |
| P1 | orders 96 (167–175) and 160 (181–189), 15 S each | 270 | 270/270 OK. Tags: true/false 150, true/true 78, dvariant 42. |

Still not exercised: branch k = d+1 of Lemma 5.2, an even-index level after an odd one, |B| ≥ 4, (Free) with odd r.

## 3. PENDING (run only when heavy computation is allowed again)

| # | test |
|---|---|
| P1 (DONE) | twotier.g on order 96 (ids 167–175) and 160 (ids 181–189), 15 random S each; tally the case tags. |
| P2 | twotier.g on P32 × C15 and P32 × C3², 8 S each. FindD uses DFS on K/G'; keep the budget at 2e5. |
| P3 (DONE) | **Tight case end to end.** G = SmallGroup(32, 27..35) × C3^4 (order 2592). Take S = {x1·g1, x2·g2, x3·g3, x1x2x3·g4}, where x1, x2, x3 generate P with pairwise distinct nontrivial commutators. First check that S is tight; this needs [x_i, x1x2x3] ≠ e for all i. Then implement Prop 5.1: choose z by Lemma 5.2, take B = S∩U with a comb or level base, and add the outer levels. Verify Hamiltonicity in Q and in G (|G| = 2592, cheap). |
| P4 | DONE for d ≤ 5 (run E). Still pending: d = 6, 7. |
| P5 | Order 64, all 66 groups, 5 random S each, with twotier.g. These are 2-groups (a mechanics check only; Witte covers them). |
