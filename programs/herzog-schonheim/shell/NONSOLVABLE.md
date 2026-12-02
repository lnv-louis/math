# Herzog–Schönheim for every non-solvable group of order at most 6719

*Status:* paper lemmas plus exact computation. A non-author referee inside the project recomputed every pair, every subgroup lattice and every constant with its own code ([nonsolvable/referee/verdict.yaml](nonsolvable/referee/verdict.yaml): PASS). The general theorem used (Theorem S) is Lean-checked; the new LSB lemmas (X, J) and the per-group constants are not. Author: Nguyen Vu Le, with Claude agents.

## Statement

**Theorem N.** Let G be a non-solvable finite group of order at most 6719, and F = G^(∞). Then every part of every coset partition of G with pairwise distinct indices contains F. Hence G satisfies the Herzog–Schönheim conjecture.

The second sentence follows because the partition descends to G/F, which is solvable of order at most 6719/60 < 1440, and Margolis–Schnabel proved the conjecture for all groups of order below 1440. **Menon's theorem is not used.** Below 1440 the statement is Margolis–Schnabel's.

Compared with [README.md](../README.md) (every group of order ≤ 5000, by profile search): Theorem N is structural, raises the bound for non-solvable groups to 6719, and needs no exception list. Solvable groups of order above 5000 are not covered here (they follow from Menon's theorem, arXiv 2611.11002, unrefereed). Order 6720 is open for this method (below).

## Method

For n in 1440..6719 and every perfect group F with |F| dividing n (GAP perfect-groups library, complete in this range), one proved theorem closes the pair (n, F), that is, gives "every part contains F" for every G of order n with G^(∞) = F:

| Rule | Source | Pairs (n ≤ 6719) |
|---|---|---|
| S1: c(F)·Π_{primes(n)} ≤ 1 | [CORES.md](CORES.md) Corollary S1 | 117 |
| T6: (*) class condition, {2,3,5}-smooth n | [SHELL.md](SHELL.md) Theorem 6 (Lean) | 42 |
| T10, T11 | [MIXED.md](MIXED.md) | 101 |
| new class-split certificate | Theorem S (Lean `ShellGen.shell_general`) with an LSB from Lemma X or Lemma J below | 48 |
| total | | 308 |

Counts are the referee's (`referee/ref_check.log`, `referee/crit.log`); the author's census (`data/census.yaml`) agrees pair by pair.

Each certificate is a class split of Λ(F) (all proper subgroup indices of F), shift sets Σ_k, constants c_k and γ, with Π_P(c_0 + γ) ≤ 1. Theorem S then gives the conclusion. 39 of the 48 certificates sit at exactly 1 and use the strictness step of Theorem S (distinct indices). Certificates: `data/certs.yaml`.

## Census to 20000 (for orientation; not claimed beyond 6719)

*Update:* the census to 20000 has since been refereed, and the 21 pairs below are settled. See [NONSOLVABLE20000.md](NONSOLVABLE20000.md) (Theorem N20000).

| | pairs (n, F), 1440 ≤ n ≤ 20000 |
|---|---|
| all | 1164 |
| closed by S1, T6, T10, T11 | 937 |
| closed by class splits | 206 |
| no Theorem S certificate exists (Lemma LB) | 21 |

The 21 are A5- or A6-type F with 2-radical and an extra prime in n (smallest: n = 6720, F = PerfectGroup(960,1) and (960,2), r = 7), plus A5 × L3(2) at 10080, PerfectGroup(14520,1), and PerfectGroup(2160,1) at 15120. Lemma LB shows Theorem S cannot close them; it says nothing about HS there. The census to 20000 was not refereed beyond 6719.

## Lemmas

Notation as in CORES.md: ℕ^P ordered coordinatewise, w(a) = ∏ p^{−a_p}, W(E) = Σ_{a∈E} w(a), Π_P = W(ℕ^P). A shift is written as an integer s (its vector v(s)). For integers, w(max(v(g), v(t)) − v(g)) = g/lcm(g, t). Up-closed sets E satisfy E + b ⊆ E, and W(E + b) = w(b)·W(E).

### Lemma X (cross-class peel; generalises SHELL.md Lemma 3)

Let U ⊆ ℕ^P be up-closed, and let E ⊆ U be up-closed. Let Σ_0 and Σ be finite shift sets, and let B_1 ⊔ … ⊔ B_m = Σ be an ordered partition with m ≥ 1. Put g_b = min B_b (coordinatewise; the gcd for integers), T_b = Σ_0 ∪ B_1 ∪ … ∪ B_{b−1}, and

κ_b = 1 − max_{t∈T_b} w(max(g_b, t) − g_b) (κ_b = 1 if T_b = ∅).

Then

W( ⋃_{s∈Σ}(E + s) ∖ ⋃_{t∈Σ_0}(U + t) ) ≤ W(E) · Σ_b w(g_b)·GP(B_b − g_b)·κ_b.

*Proof.* Put Y_0 = ⋃_{t∈Σ_0}(U + t) and X_b = ⋃_{s∈B_b}(E + s) = (⋃_{s∈B_b}(E + (s − g_b))) + g_b.

1. X_b is up-closed, and X_b ⊆ E + g_b, because E is up-closed and s ≥ g_b for s ∈ B_b.
2. By Lemma GP applied to the up-set E, W(X_b) ≤ w(g_b)·GP(B_b − g_b)·W(E).
3. Fix b and t ∈ T_b, and put e = max(g_b, t) − g_b. Then g_b + e = max(g_b, t) ≥ t.
   - If t ∈ Σ_0: X_b + e ⊆ E + max(g_b, t) ⊆ U + max(g_b, t) = (U + (max(g_b, t) − t)) + t ⊆ U + t ⊆ Y_0. This uses E ⊆ U and U up-closed.
   - If t ∈ B_{b′} with b′ < b: X_b + e ⊆ E + max(g_b, t) ⊆ E + t ⊆ X_{b′}.
4. So X_b ∖ (Y_0 ∪ X_1 ∪ … ∪ X_{b−1}) ⊆ X_b ∖ (X_b + e). X_b + e ⊆ X_b (step 1), so this set has weight W(X_b) − w(e)·W(X_b) = (1 − w(e))·W(X_b). Choose t to maximise w(e). This gives the factor κ_b.
5. ⋃_b X_b ∖ Y_0 is the disjoint union over b of X_b ∖ (Y_0 ∪ X_1 ∪ … ∪ X_{b−1}). Sum steps 2 and 4 over b. □

*Scope.* t may come from Σ_0 (the generic class, whose set is U ⊇ E) or from earlier blocks of the same class. A shift of another class j ≥ 1 is **not** allowed: only E_j + t is in the union, and E_j may be empty. The negative control NC2 in `nonsolvable/author/lsbtest.log` uses exactly that wrong rule and produces violations (ratios 4/3 and 2). Only one t per block is used: a "density" discount 1 − dens{e_t} over several t is not valid for general up-sets.

*Instances.*
- m = 1, Σ_0 = ∅: Lemma GP (d).
- Σ_0 = ∅: Lemma GP (c).
- SHELL.md Lemma 3 is Σ_0 = {10, 15}, then class A: Σ = {5} with κ = 1 − 5/10 (constant 1/10), and class B: Σ = {6} with κ = 1 − 6/30 (constant 2/15).

### Corollary (LSB of a split; rules (i)–(iii))

Let Λ_0, …, Λ_K be a class split with Σ_k the minimal elements of Λ_k. Put c_0 = GP(Σ_0), and let c_k (k ≥ 1) be the bound of Lemma X for Σ_k against Σ_0 (or GP(Σ_k), whichever is smaller). Then for every up-set U and all up-sets E_k ⊆ U:

W( ⋃_{s∈Σ_0}(U + s) ∪ ⋃_{k≥1}⋃_{s∈Σ_k}(E_k + s) ) ≤ c_0·W(U) + Σ_k c_k·W(E_k).

*Proof.* Write K_0 for the first union and K_k for the class-k union. Then W(K) ≤ W(K_0) + Σ_k W(K_k ∖ K_0) (subadditivity). Bound W(K_0) with Lemma GP, and bound each W(K_k ∖ K_0) with Lemma X applied to E = E_k. □

This is the (LSB) hypothesis of Theorem S. The constants depend only on the shift sets, not on P.

### Lemma LB (lower bound for every certificate)

Let T ⊆ Λ(F) be pairwise non-coprime. Then every Theorem S certificate for F (any classes, any valid LSB constants, not only rules (i)–(iii)) has c_0 + γ ≥ dens(⋃_{λ∈T} λℤ). So if Π_P·max_T dens(T) > 1, no Theorem S certificate exists at P.

*Proof.* Let S be the set of classes k ≥ 1 that meet T. The elements of T in these classes are pairwise non-coprime representatives, so Σ_{k∈S} c_k ≤ γ. Apply the LSB with U = ℕ^P, E_k = ℕ^P for k ∈ S, and E_k = ∅ otherwise. Every λ ∈ T lies in some class and dominates some shift s of that class, so ℕ^P + v(λ) ⊆ K. By Menon's Lemma 2.5, W(⋃_{λ∈T}(ℕ^P + v(λ))) = Π_P·dens(T). Hence Π_P·dens(T) ≤ (c_0 + Σ_{k∈S} c_k)·Π_P ≤ (c_0 + γ)·Π_P. □

Consequences:
- Every F over A5 or A6 has {6, 10, 15} ⊆ Λ(F), so L ≥ 4/15. Then any P ⊋ {2,3,5} gives Π_P·L > 1. Such F admit Theorem S certificates only for {2,3,5}-smooth n.
- 10080#1 (A5 × L3(2)) has L = 23/70 from {6, 8, 10, 14}, and Π·L = 23/16.
- 14520#1 (A5 2^1 11^2) has L = 4/15 and Π_{2,3,5,11}·L = 11/10.

### Exact weights in the tests

For a finite head set H ⊆ ℕ^P, let M be the coordinatewise maximum of H. Membership of x in ↑H depends only on min(x, M). Hence

W(↑H) = Σ_{y∈[0,M]} [y ∈ ↑H] · ∏_p f_p(y_p), with f_p(j) = p^{−j} for j < M_p and f_p(M_p) = p^{−M_p}·p/(p − 1).

This is exact, with no truncation: the tail is summed in closed form. `nonsolvable/author/lsbtest.py` evaluates it in integers over the common denominator ∏_p p^{M_p}(p − 1).

### The certificate shapes found (P = {2,3,5} unless noted)

| shape | Σ_0, c_0 | classes k ≥ 1: Σ_k, c_k (rule) | γ | c_0 + γ |
|---|---|---|---|---|
| L3(2) family (168#1, 336#1, 1344#1–2, 2688#1–3) | {14, 24}: 2·chain{7,12} = 3/28 | {8}: (1/8)(1 − 1/3) = 1/12 (ii, t = 24); {7}: (1/7)(1 − 1/2) = 1/14 (ii, t = 14) | 1/12 (7, 21 are coprime to the pure-2 class) | 4/21; Π_max = 21/4 |
| A5 × A5, index-25/125/625 radicals | {10}: 1/10 | {5}: 1/10 (ii, t = 10); {6}: 2/15 (ii, t = 10); {15}: 1/30 (ii, t = 10) | 1/6 from {6} + {15} | 4/15 (equality, strictness step) |
| index-81 radicals (4860#1, 9720#1, 9720#3, 14580#1) | {15}: 1/15 | {81}: 4/405; {5}: 2/15; {6}: 2/15; {10}: 1/15 (all ii, t = 15) | 1/5 from {5}+{10} or {6}+{10} | 4/15 (equality) |

The Σ_k listed are those of the class; each class is a union of prime supports (see `nonsolvable/data/certs.yaml`). The L3(2) shape is not the obvious split. The hand split Σ_0 = {14, 21}, {7}, {8} gives 17/84. The search puts 24 into class 0 and 21 with 7, which gives 4/21.

**Obstruction (index 16), now resolved by Lemma J below.** For every F over A5 or A6 with 16 ∈ Λ(F), the best support-level split gives 17/60 (A5 types) or 11/40 (A6 types), against L = 4/15. In Π_{2,3,5} terms these are 17/16 and 33/32. The binding set is the clique {16} + {6} with Σ_0 = {10} for A5 types, and {16} + {10} with Σ_0 = {6} for A6 types. The pure-2 class costs (1/16)(1 − 1/5) = 1/20 (or (1/16)(1 − 1/3) = 1/24), and rule (ii) forbids peeling it against the other even class. For the A5 split these constants are forced while c_0 = GP{10} = 1/10. Take U = E = ℕ^P for one class alone. Then c_{6} ≥ dens{6,10} − 1/10 = 2/15 and c_{16} ≥ dens{10,16} − 1/10 = 1/20, for any valid LSB. So with c_0 = GP(Σ_0), no finer bound for the separate classes helps. Lemma LB does not exclude these F at {2,3,5}: principal U allows c_0 = c_{6} = 7/60 and c_{16} = 1/30, which sum to 4/15. Closing them needs a joint LSB with c_0 > GP(Σ_0). Lemma J below supplies one and closes all of them at equality. The search covers only classes that are unions of prime supports.

### Lemma J (joint two-class peel; trades c_0 against two class constants)

Let U ⊆ ℕ^P be up-closed, and let A, B ⊆ U be up-closed. Let Σ_0 be finite, X = ⋃_{t′∈Σ_0}(U + t′), t ∈ Σ_0, and let b, c be shifts. Put:
- m = max(b, c) (the lcm, for integers);
- e = the least vector with b + e ≥ t and c + e ≥ t, so e_p = max(0, t_p − min(b_p, c_p)) and w(e) = gcd(t, gcd(b, c))/t;
- 0 ≤ δ ≤ (1 − w(e))·w(m).

Then

W( X ∪ (A + b) ∪ (B + c) ) ≤ (GP(Σ_0) + δ)·W(U) + ((1 − w(e))·w(b) − δ)·W(A) + ((1 − w(e))·w(c) − δ)·W(B).

*Proof.* Put Y = (A + b) ∪ (B + c) and D = A ∩ B. All of these are up-closed and have finite weight.

1. W(X ∪ Y) = W(Y) + W(X) − W(X ∩ Y).
2. **Y + e ⊆ X ∩ Y.** Y + e ⊆ Y, because Y is up-closed. Also A + b + e = (A + (b + e − t)) + t ⊆ U + t ⊆ X, because A ⊆ U, U is up-closed and b + e ≥ t. The same holds for B + c + e. So W(X ∩ Y) ≥ W(Y + e) = w(e)·W(Y).
3. By Lemma GP, W(X) ≤ GP(Σ_0)·W(U). With steps 1 and 2: W(X ∪ Y) ≤ GP(Σ_0)·W(U) + (1 − w(e))·W(Y).
4. **Overlap.** (A + b) ∩ (B + c) ⊇ D + m, since d + m = (d + (m − b)) + b ∈ A + b, and likewise for B + c. So W(Y) ≤ w(b)W(A) + w(c)W(B) − w(m)W(D).
5. **Trade.** A ∪ B ⊆ U gives W(D) = W(A) + W(B) − W(A ∪ B) ≥ W(A) + W(B) − W(U). Since 0 ≤ δ ≤ (1 − w(e))w(m) and W(D) ≥ 0: −(1 − w(e))·w(m)·W(D) ≤ −δ·W(D) ≤ −δ·(W(A) + W(B) − W(U)).
6. Insert steps 4 and 5 into step 3. □

*LSB of a split with one Lemma J pair.* Take classes k, j ≥ 1 with Σ_k = {b} and Σ_j = {c}, and A = E_k, B = E_j. Bound W(X ∪ K_k ∪ K_j) by Lemma J. Bound every other class by Lemma X against Σ_0, and add (subadditivity). So the LSB holds with

c_0 = GP(Σ_0) + δ, c_k = (1 − w(e))/b − δ, c_j = (1 − w(e))/c − δ.

γ is the Lean one (pairwise non-coprime representatives) and does not change. So each certificate is still an instance of `ShellGen.shell_general`; only its LSB hypothesis needs Lemma J, which is a paper proof. joint.py chooses δ by minimising c_0 + γ exactly (convex, piecewise linear in δ).

*Why it helps.* δ moves weight from the two classes to U. A γ-clique that contains both k and j gains δ, and a clique with one of them breaks even.

**Instances (P = {2,3,5}; Π(c_0 + γ) = 1, the strictness step of Theorem S).**

- **A5 over 2-radicals** (960#1–2, 1920#1–3, 1920#5–7, 3840#1–5, 3840#7, 7680#1–5, 15360#1–7). Σ_0 = {10}, pair b = 16, c = 6, t = 10.
  - w(e) = 2/10 = 1/5, m = 48, δ = δ_max = (4/5)/48 = 1/60.
  - c_0 = 1/10 + 1/60 = 7/60; c_{16} = (4/5)/16 − 1/60 = 1/30; c_{6} = (4/5)/6 − 1/60 = 7/60.
  - By Lemma X: c_{5} = 1/10, c_{15} = 1/30.
  - Cliques: {16, 6} gives 9/60, {6, 15} gives 9/60, {5, 15} gives 8/60. 16 and 5 are coprime to each other; 16 is coprime to 15, and 5 to 6. So γ = 3/20 and c_0 + γ = 4/15.
- **A6 over 2-radicals** (5760#1, 11520#1–3, 17280#1). Σ_0 = {6}, pair b = 16, c = 10, t = 6.
  - w(e) = 2/6 = 1/3, m = 80, δ = (2/3)/80 = 1/120.
  - c_0 = 1/6 + 1/120 = 7/40; c_{16} = 1/24 − 1/120 = 1/30; c_{10} = 1/15 − 1/120 = 7/120.
  - By Lemma X: c_{15} = 1/30.
  - Cliques: {16, 10} gives 11/120, {10, 15} gives 11/120. So γ = 11/120 and c_0 + γ = 21/120 + 11/120 = 4/15.
- Both meet Lemma LB (L = 4/15) with equality, so they are best possible for Theorem S.
- In the L3(2) family, Lemma J also reaches L = 5/28. It is not used there: rules (i)–(iii) already close all 40 pairs.

**Tests.** `nonsolvable/author/lsbtest_j.py`, seed 27416; log `nonsolvable/author/lsbtest_j.log`.
- Each CERT shape in certs.yaml gets 2000 trials with exact weights: 0 violations, max ratio 1. That includes both Lemma J shapes.
- Generic Lemma J: 464 random (b, c, t) at δ = δ_max, 4 up-set draws each: 0 violations.
- Negative controls fail, as they must: constants ×19/20 give 139–389 violations out of 400; doubling δ beyond δ_max gives 28/400 violations (ratios 1.067 and 1.032).
- verify.py re-derives c_0 = dens(Σ_0) + δ, the Lemma J constants and the bound δ ≤ δ_max from integers: PASS.

*Containments used.* Lemma J uses no containment between E_k and E_j. It uses only:
- E_k + b + e ⊆ U + t (and likewise for c);
- (E_k + b) ∩ (E_j + c) ⊇ (E_k ∩ E_j) + lcm(b, c);
- E_k ∪ E_j ⊆ U.

The block order {10,15} | {6} | {16} | {5} from the task was not used. The A5 certificate has Σ_0 = {10}, and 15 is its own class.

## Checks

| Check | Author (`nonsolvable/author/`) | Referee (`nonsolvable/referee/`, own code) |
|---|---|---|
| Coverage: all (n, F), library complete | census (`data/census.yaml`) | `lat.g`, `ref_check.py`: 49 F, 308 pairs, FAILORDERS [] |
| Λ(F) from full subgroup lattices | `lat*.g` | `lat.g` |
| Certificate constants and γ | `split.py`, `joint.py`, `verify.py` | `ref_check.py`: 20 F, 0 mismatches |
| T10/T11 scope | census | `crit.py`, `t11scope.py`: max ratio 559/630 < 1 |
| LSB falsification, exact weights | `lsbtest.py`, `lsbtest_j.py`: 0 violations | `lsbtest.py`: 0 violations; 3 negative controls fail as they must |
| Spot checks of S1/T6 | | `spot.py` |

Proofs of Lemma X, its Corollary and Lemma J were re-derived by the referee, who found no containment between different classes' up-sets.

## Trust base

- Margolis–Schnabel Theorem A (all groups of order < 1440).
- Sun 2004 Theorem 3.1 (through Theorem S).
- Theorem S and Theorem 6 (Lean, standard axioms). Lemma GP, Lemma X, Lemma J and the constants: paper plus exact computation.
- GAP 4 with the perfect-groups library and subgroup lattices.

## Reproduce

```sh
cd nonsolvable/referee
gap -q -b lat.g > lat.log      # perfect groups and lattices up to 6719
python3 -B ref_check.py        # coverage and certificate constants -> ref_check.log
python3 -B crit.py             # T10/T11 criterion -> crit.log
python3 -B t11scope.py         # T11 scope
python3 -B lsbtest.py          # LSB falsification with negative controls
python3 -B spot.py             # spot checks
```

Each script rewrites its own log; a rerun gives logs identical to the committed ones. The author's scripts are the record of the search; they ran in a working layout and need path changes to rerun.

## References

Full list: [SHELL.md](SHELL.md#references). "Menon x.y" refers to:

- [Menon] M. Menon, The Herzog–Schönheim conjecture for solvable groups, preprint (unrefereed), arXiv:2611.11002v1, 7 Nov 2026. [arXiv:2611.11002](https://arxiv.org/abs/2611.11002). Lean source: github.com/Jostamon/erdos274-hs-solvable.
