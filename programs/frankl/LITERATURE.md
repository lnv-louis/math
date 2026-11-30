# Literature map

Found through the [arXiv title search](https://export.arxiv.org/api/query?search_query=ti%3A%22union-closed%22)
and targeted arXiv lookups. Bounds below are attributed to their sources;
none is an advance claimed by this program.

| Reference | Role in the program |
| --- | --- |
| Bruhn & Schaudt, [The journey of the union-closed sets conjecture](https://arxiv.org/abs/1309.3297) | Survey of structural reductions, special cases, and Frankl-complete families; predates the constant-bound breakthrough. |
| Gilmer, [A constant lower bound for the union-closed sets conjecture](https://arxiv.org/abs/2211.09055) | First absolute bound (0.01), via entropy growth for the union of independent samples with small coordinate marginals. |
| Chase & Lovett, [Approximate union closed conjecture](https://arxiv.org/abs/2211.11689) | Gets `(3 − √5)/2` and proves sharpness in the approximate setting. That sharpness does not bound what is possible for exact union closure. |
| Liu, [Improving the Lower Bound … via Conditionally IID Coupling](https://arxiv.org/abs/2306.08824) | Conditional couplings improve the dimension-free bound; distinguishes analytic results from the stronger numerically suggested threshold. |
| Jiang, [Entropy bounds and global couplings for union-closed families](https://arxiv.org/abs/2609.08291) | Reports a computer-assisted 0.38288525 bound and a global coupling based on inverse union multiplicities. |
| Costa & Sadhu, [Beyond Liu's 0.382709 threshold](https://arxiv.org/abs/2610.02295) | Reports `c_UC ≥ 0.3828852549667978` and a ceiling for the specific inequality used there, not for entropy arguments in general. |
| Ho, [A generalization of Boppana's entropy inequality](https://arxiv.org/abs/2601.19327) | Generalizes Boppana's entropy inequality, with a Lean formalization; F6 uses Boppana's inequality as a hypothesis. |
| Tian, [Height Four and Structural Reductions at Height Five](https://arxiv.org/abs/2608.25147) | Proves the conjecture at height four and reduces height five to explicit three- and four-cover configurations. |
| Pulaj & Wood, [Local Configurations in Union-Closed Families](https://arxiv.org/abs/2301.01331) | Configuration and weighted certification tools for structural lines. |
| Marić, Vučković & Živković, [Fully Automatic, Verified Classification of all Frankl-Complete (FC(6)) Set Families](https://arxiv.org/abs/1902.08765) | Proof-assistant-checked computational baseline for FC families, a different task from the finite search in this program. |
| Koutsoukou-Argyraki & Paulson, [A Formalisation of a Special Case of the Union-Closed Conjecture in Isabelle/HOL](https://arxiv.org/abs/2609.20876) | Existing formal work on a special case; avoid treating that case as new. |

Left to Solve's [case with a triple above the small-family threshold](https://lefttosolve.com/api/problems/UnionClosed.union_closed.R1.H3.R3.H1)
is the relevant target for the first structural attack. The attack tests one
proposed method on that case; the step itself remains open.
