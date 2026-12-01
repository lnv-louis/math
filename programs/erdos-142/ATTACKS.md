# Density leaves

IDs below have the prefix `Erdos142.erdos_142.variants.lower.`. Each exact
Lean hypothesis is `def Hk` in `reductions/<id without its final .Hk>.lean`
at [Left to Solve upstream `e26322f`][tree]; its parent target drops the final
`.Rn.Hk`. The public problem API listed these six as unsolved and unblocked
on 2026-12-01. None has a `prove_Hk` in its parent reduction.

| Leaf ID suffix | Exact target | Status |
| --- | --- | --- |
| `R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R1.H1.R1.H1.R1.H2` | [H2][four]: 4-AP in a locally capped set of density at least \(2^{-i}\), when \(\log n\ge(i+2)^D\) | Follows from the preprint's claimed \(k=4\) bound. No matching Lean proof found. |
| `R1.H2.R3.H1.R2.H1.R2.H2.R1.H2.R3.H4` | [H4][cyclic]: for each \(k\ge6\), a stretched-exponential bound in prime cycles | Follows from the claimed integer bound. No matching Lean proof found. |
| `R60.H2.R2.H2.R1.H2.R2.H2` | [H2][color]: for each \(k\ge3\), \(\log N\ge B(1+\log(m+1))^B\) forces a monochromatic \(k\)-AP in any \(m\)-coloring | Follows from the claimed bound. No matching Lean proof found. |
| `R60.H3.R1.H1.R2.H1.R1.H1` | [H1][count]: more than \(P\) cyclic progression pairs (including constant ones), when \(P=p+1\) is prime, \(P\ge 2^{(d+B)^B}\), and \(|A|>P2^{-d}\) | Follows from the claimed bound by affine averaging. No matching Lean proof found. |
| `R22.H1.R2.H1` | [H1][tail]: uniform small reciprocal tails for finite \(k\)-AP-free sets | Follows from the weaker OpenAI Lean density theorem by dyadic summation. The dependency was not ported. |
| `R1.H2.R3.H1.R1.H1.R1.H1.R2.H1.R3.H4` | [H4][spectral]: stretched-exponential sparsity from two spectral inequalities only | False; [paper proof and Lean counterexample](GRAVEYARD.md). |

The sumset split in the first leaf is automatic: sums of elements of
\([0,n-1]\) lie in \([0,2n-2]\), which is the disjoint union of the two
intervals in the hypothesis (with the empty case immediate). One side
contains at least half the sums. The [sibling H1][four] proves this inline.
The local cap is a separate hypothesis; this observation does not remove it.

## Transfers from a quantitative interval bound

Suppose \(r_k(L)\le C_k L\exp[-c_k(\log L)^{\eta_k}]\).
For **H2 in the 4-AP branch**, take \(D\) so large that
\(c_4(i+2)^{D\eta_4}>\log C_4+i\log2\) for every \(i\ge1\).
Translate the interval by one and disregard the extra cap and prime
hypotheses. The permitted density strictly exceeds the 4-AP-free bound.

For **cyclic H4**, represent residues by \([1,p]\). An integer
progression of length at least two in those representatives has
\(0<d<p\), so it gives a cyclic progression with nonzero difference.
Thus the integer bound applies without a loss in density.

For **coloring H2**, one class has at least \(N/m\) points. Choose \(B\ge1\)
with \(B\eta_k\ge1\) and \(c_k B^{\eta_k}>1+|\log C_k|\). The threshold
then makes the bound strictly less than \(N/m\) for all \(m\ge1\), and
allows any fixed minimum size by enlarging \(B\). For \(m=0\) there is
no coloring; \(N=0\) fails the positive log threshold (Lean's \(\log0=0\)).

For **counting H1**, set \(\delta=2^{-d}\) and choose \(L\ge k\) so that
\(r_k(L)<\delta L/2\) and \(\log L\le C(d+1)^q\), for constants
depending only on \(k\). For example, a sufficiently large constant in
\(L=\lceil\exp(C_0(d+1)^q)\rceil\) works for an integer
\(q\ge\max(1,1/\eta_k)\). Enlarge \(B\) so that
\(P\ge 2^{(d+B)^B}>1+2L^2/\delta\) for all \(d\ge0\).
Among the \(P(P-1)\) affine copies \(x+y[1,L]\) with \(y\ne0\),
the mean occupancy fraction is \(|A|/P>\delta\). More than a
\(\delta/2\) fraction of the copies must have occupancy at least
\(\delta/2\). Each such copy contains a nonconstant \(k\)-AP in \(A\),
and a fixed cyclic ordered pair occurs in at most \(L^2\) of these
copies: its first index and index difference determine the affine map,
since \(P>L\). This gives more than \(P\) pairs even before counting the
constant ones.

For **reciprocal-tail H1**, the actual OpenAI Lean *log-log* bound suffices.
For each dyadic block \((2^j,2^{j+1}]\) the reciprocal contribution is
at most \(2^{-j}r_k(2^{j+1})\). The Lean bound makes this
\(O_k(\exp[-c'_k(\log j)^{1+\eta_k}])=O_k(j^{-2})\), uniformly in the
finite set. Taking \(M=2^J\) and sending \(J\) to infinity proves the
exact uniform quantifier order.

[tree]: https://github.com/lefttosolve2/open-math-agents/tree/e26322f602db05ee63eb5fc67dc7343af1391b23/reductions
[four]: https://github.com/lefttosolve2/open-math-agents/blob/e26322f602db05ee63eb5fc67dc7343af1391b23/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R1.H1.R1.H1.R1.lean#L14
[cyclic]: https://github.com/lefttosolve2/open-math-agents/blob/e26322f602db05ee63eb5fc67dc7343af1391b23/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1.H2.R3.lean
[color]: https://github.com/lefttosolve2/open-math-agents/blob/e26322f602db05ee63eb5fc67dc7343af1391b23/reductions/Erdos142.erdos_142.variants.lower.R60.H2.R2.H2.R1.H2.R2.lean
[count]: https://github.com/lefttosolve2/open-math-agents/blob/e26322f602db05ee63eb5fc67dc7343af1391b23/reductions/Erdos142.erdos_142.variants.lower.R60.H3.R1.H1.R2.H1.R1.lean#L11
[tail]: https://github.com/lefttosolve2/open-math-agents/blob/e26322f602db05ee63eb5fc67dc7343af1391b23/reductions/Erdos142.erdos_142.variants.lower.R22.H1.R2.lean#L17
[spectral]: https://github.com/lefttosolve2/open-math-agents/blob/e26322f602db05ee63eb5fc67dc7343af1391b23/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H1.R3.lean#L41
