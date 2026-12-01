# Novelty audit — fair traversal on prime-power Cayley graphs

Date: 2026-12-01, revised after the owner's local novelty handoff. Scope:
Gillibert's fair-traversal conjecture and the program's results on Cayley
graphs of prime-power order.

## Verdict

**Partly known.** Do not present the whole `p³`–`p⁵` theorem as new.

- 555tery publicly claimed the full order-`p³` case on 30 November 2026 at
  08:28 UTC in [issue #98](https://github.com/555tery/quandle-orbit-series/issues/98),
  about nineteen hours before this program's first `p³` proof. Their log also
  covers the subfamily of exponent-`p` class-two groups with `|G'|=p` for
  `p≥5`.
- Ming-Chih Kao's [Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000040&version=2)
  gives Lean-checked proofs for finite abelian Cayley graphs, Cartesian
  products, dihedral, dicyclic, generalized dihedral/dicyclic groups, some
  index-two power-map extensions, and many generalized Petersen families.
  Kao's companion census numerically covers every connected vertex-transitive
  graph through order 47, including orders 8, 16, 27, and 32.
- No earlier public claim was found for the remaining parts: general `p⁴`
  and `p⁵` outside 555tery's exponent-`p`/`|G'|=p` subfamily; class two at
  `p⁶` and `p⁷`; class two with `|G'| ≤ p²`; all 267 groups of order 64;
  and the partial order-729 certificates.

Confidence: about 90% that 555tery has public priority for `p³`; about 80%
that the remaining parts are new as claims. The field is days old and lives
in GitHub repositories and issue threads, so an unindexed post is possible.
“New” means no earlier public claim found, not correctness or priority in a
refereed sense.

## Claim-by-claim status

| Claim | Status |
| --- | --- |
| order `p³`, all primes and generating sets | previously claimed by 555tery, 30 Nov 2026 |
| orders 8, 16, 27, 32 | numerically covered by Kao's census through order 47; this program adds exact certificates |
| order `p⁴`, all generating sets | new outside 555tery's exponent-`p`, `|G'|=p`, `p≥5` subfamily |
| order `p⁵`, all generating sets | new outside the same subfamily |
| class two, order `p⁶` or `p⁷` | new outside the same subfamily |
| class two with `|G'| ≤ p²` | new for `|G'|=p²`, `p=3`, and exponent `p²` cases |
| all 267 groups of order 64 | no earlier complete public claim found; overlap with Kao/pmaster not fully enumerated |
| 153 of 360 higher-class groups of order 729 | no earlier public claim found; partial result |

## Sources checked

The owner's local handoff read 555tery issue #98 directly, including its
logs 3 and 5; checked Kao's repository, Palomar entry, Zenodo record, and
census; checked pmaster, Georgesfrance, Gillibert's source repository,
Left to Solve, Palomar, MathWorld, Zenodo, arXiv, `openai/math`,
`anthropics/formal-math`, `1337isnot1337/solved-conjectures`, and
`google-deepmind/formal-conjectures`; and searched GitHub issues/PRs for
fair-traversal variants. GitHub code search was unreliable during the
handoff, so absence of unindexed code is not certain.

The fair-traversal note itself is dated 17 November 2026, so it must not be
advertised as a 10-plus-year-old problem. The accurate long-history hook is
that it strengthens the Hamiltonian-path form of Lovász's problem, open
since 1970.

## Correct-use wording

Accurate:

> new claims: fair traversal for the remaining nonabelian prime-power cases —
> general p⁴ and p⁵ outside the previously claimed exponent-p/|G'|=p
> subfamily, class two at p⁶ and p⁷, class two with |G'| ≤ p², all groups
> of order 64, and partial order-729 certificates

Not accurate:

> first proof of fair traversal for all groups of order p³
>
> first partial result on Gillibert's fair traversal conjecture

## Verification caveat

Lean currently kernel-checks key coordinate identities, bijections,
inequalities, finite certificates, and mixing calculations. It does **not**
formalize the complete graph-level prime-power theorems, the group-theoretic
reductions, Witte lift, Lazard correspondence, or census enumeration. Public
posts must say “Lean-verified components,” not that the whole theorem is
Lean-verified.
