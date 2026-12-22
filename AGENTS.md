# AGENTS.md: math

This public repo holds open problems in combinatorics and group theory that Louis Le (Le Nguyen Vu) attacks with AI agents. Its readers are mathematicians, solvers and their agents. The results table is in `README.md`.

## The outcome

A result that a skeptical mathematician accepts: a new theorem, a refutation, or a formal proof that another person can rerun. A dead end that is written down well also counts, because nobody repeats it.

## A good result and its proof

- The statement is exact, and its status is named: Lean with standard axioms, paper plus exact computation, or conditional on named hypotheses.
- An agent that did not write the proof checked it line by line. Separate code repeated each computation.
- A dated literature search supports each use of "new" or "first". Prior work has credit by name.
- One command reruns the check, with exact arithmetic and pinned versions.

## Start of a session

Read `index.yaml`, `domains/board/domain.yaml`, `domains/tactics/domain.yaml`, and the last 20 lines of `log.yaml`. Then read the README of your program and its `GRAVEYARD.md` or `LOG.md`, if it has one.

## How to work

- **Own the outcome.** Louis gives the outcome and you choose the steps. Take the whole task to a finished result, not only its first part.
- **Name the test first.** Before a big task, write what a good result is and how you will prove it: a score, a check or a user path. Then work against that test.
- **Decide, then tell.** Decide the details yourself and tell Louis what you decided. Ask only when the answer changes the direction, spends money or cannot be undone. Ask one time, in one list.
- **Check in proportion.** Run the checks for what you changed one time before you push. Run a check again only after a change. For a statement, a proof or a computation that leaves the repo, check as much as the risk needs.
- **Think for yourself.** A review, a bot or another agent can be wrong. Fix each real finding and answer each wrong one with the reason. Do not wait for another agent to permit your work, except where this file asks for a check by an agent that did not write the proof.
- **Use one fresh critic** for work that people will see. A subagent that did not build it looks for faults. Then make one full pass. Two rounds is the limit.
- **Stay in scope.** List other work that you notice at the end of your report, and leave it alone.
- **Change the route after two failed fixes.** At a block, take the next fallback before you report it.
- **Break it first.** Search for a counterexample before you try a proof. A checked refutation is a result.
- **Time box.** After about 45 minutes with no progress, record the dead end and take the next line.

## Map

| Place | What it holds |
| --- | --- |
| `programs/<name>/` | One problem: README, results, code, Lean and paper. |
| `searches/left-to-solve/` | Bounded counterexample searches, with the commands that rerun them. |
| `domains/tactics/` | What works, dead ends and reusable lemmas. |
| `domains/board/` | Public leaderboard facts. |
| `index.yaml` | The map of programs and results, and the Lean and Mathlib pins. |
| `views.yaml` | Beliefs about strategy, with confidence. |

Skills: `lean-proof-writing` before you write a Lean file, `lean-proof-review` for a finished file, and `lean-verify-submission` in a fresh session before a proof leaves the repo.

## Traps

- `lake build` can pass with a `sorry`, because Lean gives only a warning. Run `#print axioms` on the final theorem. A text search misses a `sorry` in a helper.
- Each Lean folder needs its own `lean-toolchain` file. `programs/erdos552/palomar` uses a newer Lean than the other folders, because Palomar requires it.
- Never weaken a statement to make its proof pass.
- Do the literature check before the proof work. About one listed open problem in five is already solved.

## Limits of a public repo

- Write only public facts: published proofs, public leaderboard data, reusable lemmas and lessons. Write no private goals, pitches, content plans or attempts in progress.
- Never write a token, a key or an email address. Commit with the GitHub noreply address. The `pr-rules` workflow rejects a commit with a different address.
- Papers carry the author name Le Nguyen Vu. They credit AI tools in a statement, not as authors.
- Submit nothing to a journal, to arXiv or to a registry unless Louis asks for it. A verified Left to Solve solution needs no ask (Louis, 2026-12-12).

## Ship

- One result is one branch and one PR. The title states the result as a sentence. The workflows check the Lean rules, the pins and the YAML.
- Keep the YAML files lean: one fact for each line. Add one line to `log.yaml` for each event. Delete what is no longer true.
- Commit and push after each update.
