# Novelty audit — fair traversal on prime-power Cayley graphs

Date: 2026-12-01. Scope: Gillibert's fair-traversal conjecture and the
paper draft `paper/pgroups.pdf` on connected Cayley graphs of groups of
order `p³`, `p⁴`, and `p⁵`.

## Verdict

The broad prime-power theorem appears to be new, but it is **not wholly
new** and must not be announced as the first partial result on fair
traversal.

Prior public work already covers important overlapping cases:

- Ming-Chih Kao's Palomar entry
  [PALOMAR-2026-11-28-000040](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000040&version=2)
  gives Lean-checked proofs for finite abelian Cayley graphs, Cartesian
  products, dihedral, dicyclic, generalized dihedral and generalized
  dicyclic Cayley graphs, some index-two power-map extensions, and many
  generalized Petersen graph families.
- The same public ecosystem contains independent partial Lean work by
  Georges Gillibert and pmaster, including finite Dedekind groups and
  further conditional or generalized-Petersen results.

What was not found in prior work: a proof covering **every** connected
Cayley graph on **every** group of order `p³`, `p⁴`, or `p⁵`, uniformly
for every prime `p`, especially the odd nonabelian class-two,
maximal-class, and higher-class cases. That composite theorem is the
apparently new contribution. Confidence: medium-high, not absolute,
because MathSciNet is paywalled and the conjecture is only weeks old with
fast-moving public work.

## Search record

- arXiv API exact/phrase searches on 2026-12-01: `"fair traversal"`,
  `Gillibert + vertex-transitive`, `"multiset of Hamiltonian paths"`, and
  `"Hamiltonian paths" + "equally often"` returned zero papers.
- Web indexing found only Gillibert's source note, Left to Solve, Kao's
  Palomar entry, MathWorld summaries, generalized-Petersen/Lean partial
  developments, and computational census reports. No paper claiming the
  prime-power theorem was found.
- Palomar API search for `gillibert-fair-traversal` returned Kao's entry
  as the relevant registered result; its theorem names and abstract do not
  include a prime-power `p³`/`p⁴`/`p⁵` theorem.
- `openai/math` was checked for Gillibert/fair-traversal file paths and
  web-indexed content; no matching development was found. Anthropic's
  public `formal-math` repository was checked the same way; no matching
  development was found.
- Gillibert's original repository dates the fair-traversal note to
  17 November 2026. Some other conjectures in that repository are described
  as old, but this specific conjecture should not be advertised as a
  10-plus-year-old problem. The honest long-history hook is that it
  strengthens the Hamiltonian-path form of Lovász's problem, open since
  1970.

## Correct-use wording

Accurate:

> new: fair traversal for every connected Cayley graph on every group of
> order p³, p⁴ or p⁵, including the nonabelian prime-power cases, with
> overlapping abelian/dihedral/product cases previously known

Not accurate:

> first proof of any case of Gillibert's fair traversal conjecture

## Verification caveat

The paper's audit table is explicit: Lean currently kernel-checks key
coordinate identities, bijections, inequalities, finite certificates, and
mixing calculations. It does **not** yet formalize the complete graph-level
`p³` theorem, nor the group-theoretic reductions, Witte lift, Lazard
correspondence, or census enumeration. Public posts must not claim that
the whole theorem is Lean-verified until that formalization exists.
