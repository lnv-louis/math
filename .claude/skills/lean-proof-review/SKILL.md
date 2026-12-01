---
name: lean-proof-review
description: Review a Lean 4 / Mathlib proof file before submission — Mathlib style checklist, simp discipline, API-lemma hygiene. Use when checking finished proof code (own or a child's) against Mathlib conventions.
---

# Reviewing Lean proofs

Sources: leanprover `mathlib-review` checklist + trailofbits `writing-lean-proofs` review items, merged by the team on 2026-11-29.

## Checklist

- New definitions carry `@[simp]`/`@[ext]` API lemmas; watch instance diamonds; bundled morphisms/`FunLike`/`SetLike`.
- Terminal `simp` stays unsqueezed; non-terminal `simp` → `simp only [...]`. Re-derive every `simp only` list at its own site with `simp?`.
- `erw` or trailing `rfl` after `simp`/`rw` ⇒ missing API lemmas — write the lemma, don't unfold.
- Simp-normal form in statements (`<` not `>`, canonical spellings, `s.Nonempty`, `hne` in hypotheses / `hlt` in conclusions).
- `Fact` instances local only; no `set_option` debug/profiler or unscoped `maxHeartbeats` in final code; `#count_heartbeats` before believing a heartbeat budget.
- Golf only when at least as readable; one tactic per line except one-line closers.
- Linters expected on a self-contained proof file: `linter.auxLemma`, `linter.style.maxHeartbeats`, `linter.style.multiGoal`, `linter.style.setOption`, `linter.style.show`.

## Large artifacts (human audit)

- Readback (`github.com/nasqret/readback`): deformalizes a compiled artifact into readable math; enforces the signature rule (arguments/hypotheses may never be dropped). Use when a human must audit a big proof.
- Statement-vs-problem audits: wanshuiyin's `lean-formalize` pattern — adversarial check that the Lean statement really matches the informal claim — lives in `lean-verify-submission`.
