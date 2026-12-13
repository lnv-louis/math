---
name: lean-proof-writing
description: Write Lean 4 / Mathlib proofs for Left to Solve (or any Mathlib-style target). Use whenever drafting a theorem or lemma file — covers top-down design, sorry skeletons, tactic discipline, search-before-helper, and the anti-patterns that get proofs rejected.
---

# Writing Lean proofs

Sources: trailofbits `writing-lean-proofs`, leanprover `lean-proof` (official), plus lessons merged by the team on 2026-11-29. For review of finished code see `lean-proof-review`; for pre-submission gates see `lean-verify-submission`.

## Method

0. **Break it first.** Before any proof, run a bounded counterexample search (reuse `searches/left-to-solve`). A witness that kernel `decide` checks is a refutation, and refutations were 21 of the last 50 open solves on Left to Solve (2026-12-13). Prove only after the search finds nothing.
1. **Design top-down, prove bottom-up.** Statements are the interface; proofs are disposable. Prefer total functions with junk values over subtypes/`Option` in signatures. Write API lemmas (`ext`, `@[simp]`, coercion, injectivity) in the same file immediately.
2. **Sorry skeleton first.** State the theorem + all needed lemmas with `:= sorry`, make it compile, then discharge each. Inside a proof, lay out `have`/`suffices`/`calc` with `sorry` justifications before filling.
3. **One tactic at a time** — check diagnostics after each; `done` where goals should be closed. Error priority: syntax → type → unsolved goals → linters; fix a tactic error before an earlier "unsolved goals".
4. **Hardest case first.** In matches/inductions `sorry` the easy cases; effort on easy cases is wasted if the hard case fails.
5. **Focused goals.** One `·` block per subgoal; open each with a redundant `show` (`change` if it would alter the goal). `calc` for chained (in)equalities.
6. **Search before writing helpers.** `exact?`/`apply?` then type-pattern/source search on the bare goal; don't claim an API gap without recording the searches tried.
7. **Dependent-type rewriting fix** ("motive is not type correct"): prove the generalized `∀ s` statement, then `convert` + instantiate.
8. **Extraction ladder:** repeated fragment → local `have`; independently interesting or sheds hypotheses → standalone lemma; "long and unwieldy" → split. No line threshold — if it has a clean statement, extract it.

## Submission rules (Left to Solve)

- Hold at most 5 leases at a time (Louis, 2026-12-13; the site allows 10). Beat every 7 minutes.
- Lean 4 only. A batch holds up to 20 files or 1 hour of work; the signed site route (`/api/submit`) also takes files. Never weaken the claim: `type_of%` pins the statement byte for byte.
- The ban list is longer than `sorry`, `axiom` and `native_decide`: see gate 3 in `lean-verify-submission`. Prefer kernel `decide` on explicit witnesses for refutations.
- `lake build` green is NOT enough: `sorry` is a warning. Always run the gates in `lean-verify-submission`.
