# Hamiltonian cycles in Cayley graphs of order 144 and 162

Paper (3 pages): [paper/orders144-162.pdf](paper/orders144-162.pdf).

**Result (H1, computer-assisted).** Every connected Cayley graph on a group of order 144 or 162 has a Hamiltonian cycle.

This is a case of the open conjecture that every connected Cayley graph with at least three vertices has a Hamiltonian cycle. That conjecture is related to Lovász's 1969 question on vertex-transitive graphs.

## Context

- Morris and Wilk proved the result for every order kp with k < 48 and p prime ([arXiv:1805.00149](https://arxiv.org/abs/1805.00149)). Their Corollary 2 covers every order n with 2 < n < 144.
- Lehner, Maghsoudi and Miraftab proved it for every order pqrs with p, q, r, s distinct primes ([arXiv:2607.14440](https://arxiv.org/abs/2607.14440)).
- Below 200, a script over the order families of those two papers' main theorems leaves three orders: 144, 162 and 192. This work does 144 and 162.
- We did not find a result that covers 144 or 162, but the search was limited. We do not claim these orders were open, and we make no priority claim.

## Method

1. **Abelian groups.** Every connected Cayley graph on an abelian group of valence at least 3 has a Hamiltonian cycle (Chen–Quimpo 1981, as stated in Morris–Wilk, Lemma 18(1)). Valence 2 gives a cycle.
2. **Reduction.** Take a generating set S of a nonabelian group G. S contains an inclusion-minimal generating set T, and Cay(G, T) is a spanning subgraph of Cay(G, S). An automorphism of G maps Cay(G, T) to an isomorphic graph, and T and T ∪ T⁻¹ give the same edges. So it is enough to check one T in each Aut(G)-orbit of minimal generating sets, counted up to inversion of elements.
3. **Size bound.** If {s₁, …, s_k} is irredundant, the chain ⟨s₁⟩ < ⟨s₁, s₂⟩ < … < G is strictly increasing. So k ≤ Ω(|G|): 6 for 144 = 2⁴·3², and 5 for 162 = 2·3⁴.
4. **Enumeration.** `enum.g` (GAP 4.16) lists Aut-orbit representatives for all 187 nonabelian groups of order 144 and all 50 of order 162. That gives 38,067 and 2,087 sets.
5. **Search.** `ham.c` does a randomized depth-first search with degree pruning. It found a cycle for every set but one. For `SmallGroup(144,191)` with T = {1, 7, 8, 19}, `posa.c` found one with Pósa rotations.
6. **Certificates.** Each of the 40,154 sets has a word in `data/words<N>.txt.gz`. The word is a sequence of generators whose partial products visit every element once and return to the identity.

## Checks

- `replay.py` and `check.py` were written separately. Each rebuilds each group from the exported permutations and replays every word. A check fails on any word that has a letter outside T ∪ T⁻¹, repeats a vertex, misses a vertex, or does not close. It also fails on a duplicate word, a missing word, or a word for a set that is not listed. `check.py` also confirms that T generates G and is irredundant.
- `verify.sh` runs both checkers on both orders, plus four tamper tests: swap, drop, shorten and duplicate a word.
- `verify.sh --full` also runs the completeness check `enumv.c`. For each group it brute-forces every irredundant generating set of inverse classes. It then checks that each one lies in exactly one Aut-orbit of a listed set.
- `SmallGroup(162,54)` has |Aut| = 1,965,150,720, and its minimal generating sets all have size 5. For this group only, `enumv.c` counts the sets (123,845,436, split by number of involutions). `g54.g` checks that the count equals the sum of the GAP orbit sizes of the five listed sets.
- `autexp.g` checks that `IdGroup` of each exported permutation group matches its SmallGroup id, and that the ids are exactly the nonabelian ones.

## Trust base

- GAP's SmallGroups library and `IdGroup`, for the list of groups. GAP's `AutomorphismGroup`, for the orbit representatives.
- Everything else is checked in our own code: automorphism generators, counts and walks.
- Not formalized in Lean.

## Reproduce

```sh
sh verify.sh          # replay plus tamper tests, a few minutes
sh verify.sh --full   # adds the completeness check (C compiler), about 10 minutes
```

To regenerate the data, run GAP with `export.g` (set `N`), `autexp.g` and `enum.g`. Then run `ham` and `posa` on the exported tables.
