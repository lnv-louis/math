# Palomar submission checklist

Palomar states no deadline (checked 2026-12-16).
Form: https://submit.palomar-registry.org/ (sign in with GitHub).
Field names below come from Palomar's CONTRIBUTING.md (sections 4, 6.1, 9).
The form itself was not opened from here, so its labels can differ.

| Field | Answer |
| --- | --- |
| Repository | `lnv-louis/math` |
| Commit | full 40-character SHA of `main` after PR #108 merges |
| Selected project | `programs/erdos552/palomar` |
| Comparator configuration | `programs/erdos552/palomar/comparator.json` |
| Metadata | `programs/erdos552/palomar/formalization.yaml` |
| Authorisation basis | yours to answer: responsible author or maintainer, or approval from one |

Before you submit:

1. CI `erdos552-palomar` is green on that commit (build, axioms, `lake comparator`).
2. `project.authors` and `project.responsible_maintainers` name Le Nguyen Vu (owner decision).
3. The root `LICENSE` is Apache-2.0, which Palomar accepts; other licences are possible.

After review, registration is permanent, and the decision to register is yours.
Expect editorial review to test notability: the result is an exact Ramsey value
(upper bound by L. Boza, arXiv:2409.12770v1; lower bound by our witness), not
progress on #552(ii).
