# Graveyard

## Spectral H4 is false

For each integer \(M\ge1\), set \(S=[1,M]\). Bertrand's postulate gives a
prime \(2M<p\le4M\). Its image \(E\) modulo \(p\) has \(M\) points. In
the [spectral H4 leaf](ATTACKS.md), take \(\xi=0\) and \(\alpha=M/p\).
Then the spectral sum is
\[
  \mathrm{Sp}=\sum_{h\bmod p}\left(|E\cap(E-h)|-M^2/p\right)^2.
\]
For \(0\le h\le\lfloor M/4\rfloor\), the overlap has at least \(M-h\)
points and \(M^2/p<M/2\). Each such correlation is at least \(M/4\).
There are at least \(M/4\) such shifts, so \(\mathrm{Sp}\ge M^3/64\).
Also \(\mathrm{Sp}\le p^3\) because the balanced indicator is bounded by
one. The constant graph \(\xi=0\) has additive energy \(p^3\): any first
three coordinates determine the fourth.

Since \(M\le M^2\) and \(\alpha^4p^2\le M^2\), the eighth power in H4
is at most \(M^{16}\), which is at most \(3^8p^{13}\mathrm{Sp}\).
The second inequality is \(\mathrm{Sp}^4\le p^9p^3\).
Thus every antecedent holds, but the conclusion would assert
\(1\le C\exp[-c(\log M)^\varepsilon]\) eventually, impossible for any
positive \(C,c,\varepsilon\). [Lean](SpectralCounterexample.lean) proves
this contradiction.

This refutes the unrestricted spectral implication, not the 4-AP-free
extremal bound: a full interval contains 4-APs. The parent uses H4 only
after taking an AP-free set, but H4 itself does not impose that hypothesis.

## The Lean and paper bounds are not interchangeable

At density \(\delta\), the current Lean density theorem forces an AP at a
scale with \(\log\log N\) of order \((\log(1/\delta))^{1/(1+\eta)}\).
The stretched-exponential leaves instead permit \(\log N\) polynomial
in \(\log(1/\delta)\). Replacing the preprint's bound by the Lean bound
therefore fails even after changing constants.
