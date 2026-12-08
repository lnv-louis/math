# Three values of R(C4, K_{1,n})

Write f(n) = R(C4, K_{1,n}). Then f(n) > N exactly when some C4-free graph on N vertices has minimum degree at least N − n.

| n | f(n) | lower bound | upper bound |
| --- | --- | --- | --- |
| 83 | **93** | [witness92.edges](witness92.edges) | Theorem 2 (eigenvalues) |
| 102 | **113** | [witness112.edges](witness112.edges) | Boza, arXiv v1, Prop. 12 (parity; Theorem 1 below) |
| 51 | **59** | Boza's table (59) | Theorem 2 with m = 7 |

None of these n gives a saving for Erdős #552(ii), since f(n) > n + √n in each case. Erdős #552(ii) is still open.

## Lemma (regularity)

Let n = m² + 2 and N = m² + m + 3 with m ≥ 3. Suppose G is C4-free on N vertices with minimum degree at least m + 1. Then G is (m+1)-regular.

*Proof.* Let v have degree D. Each neighbour u of v has at most one other neighbour inside N(v), so u has at least m − 1 neighbours outside {v} ∪ N(v). These sets are disjoint for different u, because G has no C4. So N ≥ 1 + D + D(m − 1) = 1 + Dm. If D ≥ m + 2, this gives N ≥ m² + 2m + 1, which exceeds N because m ≥ 3. ∎

## Theorem 1: f(m² + 2) ≤ m² + m + 3 when m ≥ 4 is even

This is a special case of Boza's Theorem 5 in arXiv:2409.12770v1 (2024). His Proposition 12 there states f(102) ≤ 113. Version 2 of that paper drops both, and an earlier version of this page missed them.

By the lemma, a counterexample would be (m+1)-regular on m² + m + 3 vertices. Both numbers are odd, so the degree sum is odd, which is impossible. At m = 10 this gives f(102) ≤ 113.

## Theorem 2: f(83) ≤ 93 and f(51) ≤ 59

Take m ∈ {7, 9} and k = m + 1. Suppose G is k-regular, C4-free, on N = m² + m + 3 vertices, with adjacency matrix A.

1. **The matrix C.** The endpoints w ≠ v of the k(k−1) = m² + m paths v–u–w are distinct, because G has no C4. So exactly two vertices w ≠ v share no neighbour with v. Hence A² = mI + J − C, where C is the adjacency matrix of a 2-regular graph.
2. **Commuting.** C = mI + J − A² is a polynomial in A and J, so it commutes with A.
3. **Eigenvalues on 1⊥.** On a common eigenvector orthogonal to the all-ones vector, θ² = m − μ, where μ is an eigenvalue of C. Every eigenvalue of a d-cycle (d ≤ N) is conjugate to 2cos(2π/d′) for some d′ dividing d. So θ is a root of P_{d′}(m − x²), where P_{d′} is the minimal polynomial of 2cos(2π/d′). Also θ ≠ k, since k² > m + 2.
4. **The computer check.** [check_values.py](check_values.py) uses exact algebra in sympy. For m = 9 and every d′ ≤ 93, P_{d′}(9 − x²) is irreducible over Q, except at d′ = 4, where it equals (x − 3)(x + 3). For m = 7 and every d′ ≤ 59, the only exception is d′ = 2, also giving (x − 3)(x + 3).
5. **The trace.** The characteristic polynomial of A divided by (x − k) has rational coefficients. Each of its irreducible factors other than x ∓ 3 is an even polynomial, so its roots sum to 0. Let a and b be the multiplicities of 3 and −3. Then 0 = tr A = k + 3(a − b). But k = 10 and k = 8 are not divisible by 3. ∎

At m = 9 this gives f(83) ≤ 93, and at m = 7 it gives f(51) ≤ 59.

Theorem 2 is the case m ∈ {7, 9} of a general result for odd m, proved in [ODD_M.md](ODD_M.md).

## Lower bounds

- **n = 83:** [witness92.edges](witness92.edges) is a 9-regular C4-free graph on 92 vertices, so f(83) ≥ 93.
- **n = 102:** [witness112.edges](witness112.edges) is a 10-regular C4-free graph on 112 vertices, so f(102) ≥ 113.
- **Origin of the witnesses:** both were found by SAT searches with a prescribed cyclic symmetry, Z₂₃ for the 92-vertex graph and Z₂₈ for the 112-vertex graph.
- **Second check:** a second, independent program re-checked both graphs. `python3 -B check_values.py` repeats the check in under a second; Part 2 needs sympy and takes about 20 s.
- **n = 51:** f(51) ≥ 59 is in Boza's table, which lists 59 ≤ f(51) ≤ 60.

## Literature

The upper bound f(102) ≤ 113 is Boza's (arXiv v1, Prop. 12). Apart from that, we could not find these values in the literature. This is a negative search result, not a priority claim.

Searched sources:
- Radziszowski's dynamic survey DS1, revision 18 (Table IVa ends at n = 41).
- Boza, arXiv:2409.12770v2 (table to n = 82; f(51) listed as 59 or 60) and v1 (Theorem 5, Prop. 12).
- The Chen–Zhang–Zhang survey (2025), read in full.
- Wu, Sun and Radziszowski (2015), author preprint (its Table 2).
- Zhang, Chen and Cheng (2017), both papers: abstracts and the survey only.
- Wu, Sun, Zhang and Radziszowski (2015): abstract only (later read in full; see [ODD_M.md](ODD_M.md)).
- Parsons (1975, 1976): only through the survey's citations (later read; see [ODD_M.md](ODD_M.md)).
- erdosproblems.com #552 and #85 with the forum thread.
- OEIS A006672.

For n = 102, the value 113 is what the Zhang–Chen–Cheng family f(q(q−1) − t) = q² − t (q an odd prime power) gives at q = 11, t = 8. That is one step past their range t ≤ 6.

The best published upper bound we found for n = 83 is 94, from f(n) ≤ n + ⌈√n⌉ + 1 (Parsons). For n = 102 it is 113 (Boza, arXiv v1).

Status: Theorem 1 and the lemma are short and were checked by hand. Theorem 2 combines a paper argument with an exact sympy computation. Two separate sessions checked both parts. Nothing here is in Lean.

## References

- L. Boza, Exact values and bounds for Ramsey numbers of C4 versus a star graph, arXiv:2409.12770 (v1 2024, v2 2026).
- T. D. Parsons, Ramsey graphs and block designs. I, *Trans. Amer. Math. Soc.* 209 (1975) 33–44.
- S. P. Radziszowski, Small Ramsey numbers, *Electron. J. Combin.* Dynamic Survey DS1.
- X. Zhang, Y. Chen, T. C. E. Cheng, Some values of Ramsey numbers for C4 versus stars, *Finite Fields Appl.* 45 (2017) 73–85.
- Chen, Zhang, Zhang, survey of Ramsey numbers of C4 versus stars, *Adv. Math. (China)* 54(2) (2025) 292–314 (authors' initials and title not checked here).
- Y. Wu, Y. Sun, S. P. Radziszowski, *Discrete Appl. Math.* 186 (2015) (title and pages not checked here).
- Y. Wu, Y. Sun, R. Zhang, S. P. Radziszowski, Ramsey numbers of C4 versus wheels and stars, *Graphs Combin.* (2015) 2437–2446.
