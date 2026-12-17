# Hamiltonian cycles in Cayley graphs of order 144, 162 and 192

Paper (5 pages, all three orders): [paper/orders144-162-192.pdf](paper/orders144-162-192.pdf).

**Result (H1, computer-assisted).** Every connected Cayley graph on a group of order 144 or 162 has a Hamiltonian cycle.

This is a case of the open conjecture that every connected Cayley graph with at least three vertices has a Hamiltonian cycle. That conjecture is related to Lovász's 1969 question on vertex-transitive graphs.

## Context

- Morris and Wilk proved the result for every order kp with k < 48 and p prime ([arXiv:1805.00149](https://arxiv.org/abs/1805.00149)). Their Corollary 2 covers every order n with 2 < n < 144.
- Lehner, Maghsoudi and Miraftab proved it for every order pqrs with p, q, r, s distinct primes ([arXiv:2607.14440](https://arxiv.org/abs/2607.14440)).
- Below 200, a script over the order families of those two papers' main theorems leaves three orders: 144, 162 and 192. H1 does 144 and 162; H2 (below) does 192.
- We did not find a result that covers 144 or 162, but the search was limited. We do not claim these orders were open, and we make no priority claim.

## Method

1. **Abelian groups.** Every connected Cayley graph on an abelian group of valence at least 3 has a Hamiltonian cycle (Chen–Quimpo 1981; Morris–Wilk, Theorem 5.5 in the arXiv v2 PDF). Valence 2 gives a cycle.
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
- Outside comparison: Xiao and Zhong ([arXiv:2612.19857](https://arxiv.org/abs/2612.19857), 12 December 2026) list orbit counts for five groups of order 144 (SmallGroup ids 184, 183, 128, 182, 122). Our counts agree: 34, 826, 95, 42, 209.
- `autexp.g` checks that `IdGroup` of each exported permutation group matches its SmallGroup id, and that the ids are exactly the nonabelian ones.

## Trust base

- GAP's SmallGroups library and `IdGroup`, for the list of groups. For `SmallGroup(162,54)` only, the orbit sizes that GAP computes from the exported automorphisms. `AutomorphismGroup` is not trusted for the other groups: `enumv.c` checks that each exported generator is an automorphism and that every generating set lies in exactly one listed orbit.
- Everything else is checked in our own code: automorphism generators, counts and walks.
- Not formalized in Lean.

## Reproduce

```sh
sh verify.sh          # replay plus tamper tests, a few minutes
sh verify.sh --full   # adds the completeness check (C compiler), about 10 minutes
```

To regenerate the data, run GAP with `export.g` (set `N`), `autexp.g` and `enum.g`. Then run `ham` and `posa` on the exported tables.

## H2 — order 192

Paper: [paper/orders144-162-192.pdf](paper/orders144-162-192.pdf), the same file as for H1.

**Result (H2, computer-assisted).** Every connected Cayley graph on a group of order 192 has a Hamiltonian cycle.

**Corollary.** With Morris–Wilk, Witte and H1, every connected Cayley graph on n vertices, 3 ≤ n < 216, has a Hamiltonian cycle.

Status: computer-assisted. The trust base is GAP (see below). Not formalized in Lean.

### Context

- 192 = 64·3 = 2⁶·3. It is not of the form kp with k < 48, so Morris–Wilk Theorem 1.1 ([arXiv:1805.00149](https://arxiv.org/abs/1805.00149)) does not cover it. It is not a prime power, so Witte's theorem does not either.
- The corollary: every n with 3 ≤ n < 216 is a prime power or kp with k < 48, except 144, 162 and 192. Morris–Wilk Theorem 1.1 and Witte cover the rest. A script over 3 ≤ n < 216 confirms this.
- Novelty check, 12 December 2026: arXiv listings, papers citing Morris–Wilk and Lehner–Maghsoudi–Miraftab, Morris's pages, GitHub issues and repos. Not searched: X (one web search), Palomar, Zenodo, MathOverflow, the Left to Solve page.
- We could not find a result that covers order 192 in the literature. The search was limited. We do not claim that this order was open, and we make no priority claim.

### Method

1. **Theorem cuts.** GAP lists 1543 groups of order 192. `cut192.g` sorts them by the commutator subgroup G′. The list is in `data/cuts192.txt.gz`.
   - 11 abelian groups: Chen–Quimpo 1981 (Morris–Wilk, Theorem 5.5) for valence at least 3; valence 2 gives a cycle.
   - 120 groups with G′ cyclic of prime-power order: Keating–Witte 1985. We take the statement from Ghaderpour–Morris (arXiv:1111.6216), Theorem 1.1, which also credits Marušič and Durnberger, and Morris–Wilk, Theorem 5.2. We did not read the Keating–Witte original.
   - 126 groups with |G′| = 6 = 2·3: Morris, Art Discrete Appl. Math. 1 (2018), Theorem 1.3 ([arXiv:1703.06377](https://arxiv.org/abs/1703.06377)). It needs |G′| = 2p with p an odd prime.
   - 1286 groups left, with |G′| in {4, 8, 12, 16, 24, 32, 48, 64, 96}. In these, |G′| is not 2p, and G′ is not cyclic of prime-power order.
2. **Reduction.** This is the same as H1. It is enough to check one inclusion-minimal generating set T in each Aut(G)-orbit, counted up to inversion of elements. An irredundant set has at most Ω(192) = 7 elements.
3. **Enumeration.** `src192/export192.g` exports each group, and `src192/autgen192.g` exports generators of Aut(G). `src192/enum2.c` checks each generator, brute-forces every irredundant generating set of inverse classes, and keeps one per Aut-orbit. That gives 2,118,447 sets, which stand for 1,040,829,032 irredundant generating sets. The largest has 6 elements.
4. **Search.** `src192/ham.c` (depth-first search with degree pruning) found a cycle for 2,118,439 sets. `src192/posa.c` (Pósa rotations) found 4 more. For the last 4 sets, `src192/satham.py` found a cycle with a SAT encoding (successor variables, lazy subtour cuts, CaDiCaL). The 4 sets are `SmallGroup(192,181)` with {1, 51}, 950 and 953 with {1, 16, 75}, and 961 with {1, 6, 32}.
5. **Certificates.** Each set has a word. The word is a sequence of generators whose partial products visit every element once and return to the identity. The 4 SAT words are in `data/words192-sat.txt.gz`. The other 2,118,443 words are in the release asset `words192.enc.xz` (166 MB) at https://github.com/lnv-louis/math/releases/tag/lovasz-h2-words, sha256 `3eb7787896507e0bd5a1a2cb5ec5f2aa6a48386f18a56271babe2aceb9da0ec5`. It stores each word as letters over the elements it uses; `decode192.py` turns it back into the plain form (1.27 GB), and `encode192.py` is the inverse.

### Checks

- `check192.py` was written separately from the search code and from the pipeline's replay. It rebuilds each group from the exported permutations and replays all 2,118,447 words. It fails on any word that has a letter outside T ∪ T⁻¹, repeats a vertex, misses a vertex, or does not close. It also fails on a duplicate word, a missing word, or a word for a set that is not listed.
- `comp192.c` checks completeness. A non-author agent wrote it. For each of the 1286 groups, it brute-forces every irredundant generating set of inverse classes over the subgroup lattice. It finds 1,040,829,032 sets and checks that each one lies in the Aut-orbit of exactly one listed set. It also checks that each listed set generates G and is irredundant, and that each exported Aut generator is a bijective homomorphism. If GAP returned only a subgroup of Aut(G), the check would still be sound.
- The same agent recomputed the theorem cuts in GAP. It checked that `IdGroup` of each exported permutation group matches its SmallGroup id, and replayed a random sample of 59,859 words with its own code.
- `verify192.sh` runs the cut counts, the full replay, four tamper tests (swap, drop, shorten and duplicate a word), the completeness check, and a negative test for it (one listed set dropped). With `GAP=…` set, it also reruns `cut192.g`. A run on 12 December 2026 passed: all 2,118,447 words replay, all 1286 groups are complete, and the GAP cuts and `IdGroup` binding match (the GAP step, `cut192.g` on GAP 4.16.1, was run separately and matched).

### Trust base

- GAP's SmallGroups library, for the list of the 1543 groups. GAP's `DerivedSubgroup`, `IsCyclic` and `IdGroup`, for the theorem cuts and to bind the exported groups to their ids.
- The three cited theorems. The Keating–Witte statement comes from later papers.
- Everything else is checked in our own code: automorphism generators, completeness and walks. GAP's `AutomorphismGroup` and the SAT solver are not trusted.
- Not formalized in Lean.

### Reproduce

```sh
sh verify192.sh /path/to/words192.enc.xz   # full replay plus completeness, 2 cores, about 13 minutes, about 50 MB in TMPDIR
sh verify192.sh --quick                    # everything except the full replay
GAP=/path/to/gap sh verify192.sh --quick   # also recomputes the cuts and the IdGroup binding
```

To regenerate the data, run GAP with `src192/export192.g` and `src192/autgen192.g` on the residual ids. Then run `src192/enum2.c`, then `ham` and `posa` (build with `src192/common.h`, MAXN 192), then `src192/merge.py`. For the 4 sets left after that, run `src192/extract.py` and `src192/satham.py`.

### What is not claimed

- No formal proof. The result rests on GAP and on our code, and it has not been formalized in Lean.
- Not refereed. The checks were rechecked by a non-author agent.
- We do not claim that order 192 was open. We could not find it in the literature.
- We read the Keating–Witte theorem only as stated by later papers.
- Nothing about orders 216, 240, 270, 288 or 300. The families in Morris–Wilk Theorem 1.1 and Lehner–Maghsoudi–Miraftab Theorem 1.1 do not cover them.
- We did not check whether other structural theorems (for example, on nilpotent groups) already cover some of the 1286 residual groups.
