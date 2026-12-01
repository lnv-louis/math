---
name: lean-verify-submission
description: Rigorous pre-submission verification of a Lean 4 proof for Left to Solve — fresh-session recheck, statement-vs-problem match, axiom audit. Invoke in the verifier session (a session that did NOT author the proof) before any PR is opened.
---

# Verifying a proof before submission

Three independent gates, all required. The verifier must be a fresh session, not the author.

## 1. Fresh-session compile recheck

- In a clean checkout (no author working state): `OMA_FC=.oma/formal-conjectures tools/check.sh` (or `tools/oma.sh check <id>`).
- `lake build` green is the floor only: `sorry` is a warning, builds pass with sorries.
- Prove each gate can fail before trusting it passes (misspelled `weak.` options are silently ignored).

## 2. Statement match (adversarial)

- Diff the proved theorem's statement against the problem statement: same proposition, not a special case, corollary, or weakened form.
- Check every hypothesis is used only as given — no extra assumptions smuggled in, no stronger conclusion needed dropped.
- Wanshuiyin pattern: argue both directions — could this statement prove something weaker than asked, or does it assume something not in the problem?

## 3. Axiom audit

- `#print axioms <theorem>` on the final statement — not grep. Grep misses `sorry` hidden in helpers and `native_decide`.
- Expected footprint: `[propext, Classical.choice, Quot.sound]`. Left to Solve allows only these three: any other axiom (incl. `sorryAx`, `Lean.ofReduceBool` from `native_decide`, any custom `axiom`) = reject.
- Audit the theorem's transitive dependencies, not just the file.

## Fail → reject

Any failure means the proof does not ship: send back to the author with the failing gate and evidence. Never patch a statement to make it pass.
