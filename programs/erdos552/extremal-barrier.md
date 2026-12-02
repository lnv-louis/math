# Erdős 552(ii) and the linear-error extremal problem

Write \(R_n=R(C_4,K_{1,n})\), with \(n\) leaves, and
\(h(N)=\max\{\delta(G): |V(G)|=N,\ C_4\nsubseteq G\}\) for finite simple
graphs. A graph on \(N\) vertices has a complement with no \(K_{1,n}\)
if and only if \(N-1-\delta(G)\le n-1\). Consequently
\[
R_n>N\quad\Longleftrightarrow\quad h(N)\ge N-n.
\]

**Exact equivalence, with constants.** The negation of 552(ii) is
\(\exists C>0\ \forall n\gg1:\ R_n>n+\sqrt n-C\).
This is equivalent to
\(\exists D>0\ \forall N\gg1:\ h(N)\ge\sqrt N-D\).

- Given \(C\), set \(M_n=\lfloor n+\sqrt n-C\rfloor\).
  Since \(R_n\) is integer, the strict inequality gives \(R_n>M_n\).
  Also \(\sqrt{M_n}<\sqrt n+\tfrac12\) and
  \(M_n-n>\sqrt n-C-1\), so \(h(M_n)>\sqrt{M_n}-C-\tfrac32\).
  The \(M_n\) are unbounded and their consecutive increments are 1 or 2.
  For each sufficiently large \(N\), take \(M_n=N\) or \(M_n=N+1\).
  Deleting one vertex if needed loses at most one in minimum degree,
  so \(D=C+\tfrac52\) suffices.
- Given \(D\), take \(C=D\) and \(N=M_n\). Then \(N\ge n\) for
  large \(n\) and \(h(N)\ge\sqrt N-D\ge\sqrt n-C\ge N-n\).
  Hence \(R_n>M_n\), equivalently \(R_n>n+\sqrt n-C\).

**Barrier.** The degree condition would give
\(\operatorname{ex}(N,C_4)\ge \tfrac12 N^{3/2}-\tfrac D2 N\)
by summing the degrees. For the reverse side of the error estimate,
every pair of vertices has at most one common neighbor, hence
\(\sum_v\binom{d(v)}2\le\binom N2\). Jensen's inequality gives
the Reiman bound
\[
\operatorname{ex}(N,C_4)\le \frac N4(1+\sqrt{4N-3})
=\frac12 N^{3/2}+\frac14N+O(\sqrt N).
\]
Thus the Ramsey negation implies the all-order estimate
\(\operatorname{ex}(N,C_4)=\tfrac12 N^{3/2}+O(N)\).
This is the weaker estimate Erdős said would satisfy him
([problem 765 and historical references](https://www.erdosproblems.com/765));
I found no proof of its all-order lower bound. Only the forward
implication is established here: the edge estimate directly controls
average degree, not the minimum degree at the same order.

## What the known bounds give

- **Published all-order lower bound.** He–Ma–Yang,
  [Some Exact Results on 4-Cycles, Proposition 7.1](https://doi.org/10.4208/csiam-am.SO-2021-0006),
  give \(\operatorname{ex}(N,C_4)\ge \tfrac12 N^{3/2}-3N^{1.2625}+N\)
  for all sufficiently large \(N\), using [Baker–Harman–Pintz's](https://doi.org/10.1112/plms/83.3.532)
  prime-in-short-interval exponent \(21/40\). For the exponent transfer
  put \(x=(\sqrt{4N-3}-1)/2\) and use a prime
  \(p\in[x-O(x^\theta),x]\). An orthogonal polarity graph supplies
  \(p(p+1)^2/2\) edges on \(p^2+p+1\le N\) vertices. Padding with
  isolates preserves \(C_4\)-freeness, and expanding
  \(p=\sqrt N-O(N^{\theta/2}+1)\) shows the edge shortfall is
  \(O(N^{1+\theta/2})\). Padding itself gives no useful minimum degree.
- **Recent prime-gap transfer.** Applying the same argument to
  [Li's preprint, arXiv:2610.18923v2, Theorem 3](https://arxiv.org/html/2610.18923v2)
  gives error \(O(N^{1.26-\eta/2})\) for some computable \(\eta>0\)
  (using a smaller \(\eta\) if necessary). This is a consequence of the
  preprint's prime-gap theorem, not a new proof of that theorem.
  Even hypothetical \(O(\log^2 x)\) gaps give
  \(O(N\log^2 N)\) by this route, not \(O(N)\).
- **Exact special orders.** Brown and Erdős–Rényi–Sós supply the
  polarity lower bound above for prime powers. [Füredi (1983)](https://doi.org/10.1016/0095-8956(83)90018-7)
  gives equality for powers of two; [Füredi (1996)](https://www.renyi.hu/~furedi/PUBS3/furedi_148_C4-free_JCTB1996.pdf)
  gives the matching upper bound for every integer \(q\ge14\), hence
  equality for prime powers in that range. At the adjacent order
  \(q^2+q\), [Firke–Kosek–Nash–Williford](https://arxiv.org/abs/1201.4912)
  give the upper bound \(q(q+1)^2/2-q\) for even \(q\), attained
  for powers of two. These exact families do not give the all-order
  linear-error lower bound.
- **No contradiction from the stronger conjecture's failure.**
  [Ma–Yang (2023)](https://doi.org/10.1112/blms.12810) show that there
  is a positive-density set of orders with
  \(\operatorname{ex}(N,C_4)\le\tfrac12N^{3/2}+(\tfrac14-\varepsilon)N\)
  for a fixed \(\varepsilon>0\). This rules out the specific second term
  \(N/4+o(N)\), not an unspecified two-sided \(O(N)\) error.
