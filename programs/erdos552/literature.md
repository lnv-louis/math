# Erdős 552(ii): literature on large and non-prime-square leaf counts

Write \(f(n)=R(C_4,K_{1,n})\) and \(E(n)=f(n)-n-\sqrt n\).
Part (ii) asks whether \(\liminf E(n)=-\infty\); its negation is
an eventual constant lower bound on \(E\).

## General bounds

- **Parsons (1975)**, [Ramsey Graphs and Block Designs I](https://doi.org/10.1090/S0002-9947-1975-0396317-X):
  \(f(n)\le n+\lceil\sqrt n\rceil+1\) for \(n\ge2\), and
  \(f(m^2+1)\le m^2+m+2\) for **every** positive integer \(m\) (no prime-power hypothesis on this upper bound).
  Both prime-power equalities are \(f(q^2)=q^2+q+1\) and \(f(q^2+1)=q^2+q+2\).
  The general and special bounds are summarized in Theorems 2.1–2.2 of the
  [2025 Chen–Zhang–Zhang review](https://doi.org/10.11845/SXJZ.2024006A).
- **Burr–Erdős–Faudree–Rousseau–Schelp (1989)**,
  [Some Complete Bipartite Graph–Tree Ramsey Numbers](https://www.renyi.hu/~p_erdos/1989-32.pdf),
  Theorem 2: if consecutive prime gaps are eventually \(<p^\alpha\), then
  \(f(n)>n+\lfloor\sqrt n-6n^{\alpha/2}\rfloor\) for all sufficiently large \(n\).
  The proof chooses the first prime above \(\sqrt n\) and randomly deletes vertices
  from a polarity graph. The catalogue's \(11/40=0.275\) is the classical exponent;
  the 2025 review reports \(O(n^{21/80})\) with Baker–Harman–Pintz.
  For recent number-theory preprints, [Li 2308.04458v8](https://arxiv.org/abs/2308.04458v8)
  gives prime-in-short-interval exponent \(0.52\); [Li 2610.18923v2, Theorem 3](https://arxiv.org/html/2610.18923v2)
  claims \(0.52-\eta\) for some computable \(\eta>0\), also indexed in the
  [Exponent Database, Theorem 15.8](https://teorth.github.io/expdb/blueprint/primes-sec.html).
  Applying the 1989 theorem with any \(\alpha\in(0.52-\eta,0.52)\) gives a
  preprint-based deficit exponent strictly under \(0.26\). This is a transfer
  of a cited theorem, not an independent check of the analytic number theory.
  Even Cramér would give only \(n^{o(1)}\) by that theorem as stated, not \(O(1)\).
- **Boza**, [arXiv:2409.12770v2](https://arxiv.org/abs/2409.12770v2),
  Theorem 4: if \(m\equiv2\bmod6\) and \(m\ge8\), then
  \(f(m^2+3)\le m^2+m+4=n+\lfloor\sqrt n\rfloor+1\).
  For \(m\ge8\) the only integer \(q\) with \(|m^2+3-q^2|\le q\)
  is \(m\): at \(q=m-1\) the difference is \(2m+2\), and at \(q=m+1\)
  it is \(2m-2\); the violations grow outward. For all such \(m\) except
  powers of two, this is an upper bound outside **every** prime-power
  window \([q^2-q,q^2+q]\). It does not force a negative \(E(n)\), as
  \(m+1>\sqrt{m^2+3}\). No verified \(n+\lfloor\sqrt n\rfloor\) bound
  for infinitely many \(n\) was located in these sources; even such a
  bound would guarantee at most a subunit deficit, not an unbounded one.
- **Zhang–Chen–Cheng**, [Finite Fields and Their Applications (2017)](https://doi.org/10.1016/j.ffa.2016.11.012),
  Lemma 2: \(f(\ell(\ell+1)-t)\le(\ell+1)^2-t\) for even
  \(\ell\ge4\) and \(t=2,4,\ldots,\ell-2\), with no field-order hypothesis.
  This is \(n+\lceil\sqrt n\rceil\), one below Parsons in this range,
  not a negative-deficit upper bound. That paper's question whether
  \(f(n)\in n+\lceil\sqrt n\rceil+\{0,1\}\) for every \(n\ge2\)
  would imply the negation if answered affirmatively.

## Exact values, with wheel notation normalized

- **Parsons (1976)**, [Graphs from Projective Planes](https://doi.org/10.1007/BF01834128):
  \(f(q^2-t)=q^2+q-t+1\) if \(q\) is an even prime power,
  \(1\le t\le q+1\), \(t\ne q\); or \(q\) is an odd prime power and
  \(t\) is even, \(0\le t\le2\lceil q/4\rceil\).
  **Zhang–Chen–Cheng (2017)**, [Polarity Graphs and Ramsey Numbers](https://doi.org/10.1016/j.disc.2016.12.005),
  Theorem 4, extends the odd-\(q\) formula to
  \(1\le t\le2\lceil q/4\rceil\), \(t\ne2\lceil q/4\rceil-1\).
  Some witnesses use edge modifications, not just induced deletion.
- **Zhang–Chen–Cheng, FFA (2017)**, Theorems 6–7:
  \(f((q-1)^2+t)=(q-1)^2+q+t\) for \(q\ge4\) an even prime power,
  \(t\in\{-2,0,1\}\); and \(f(q(q-1)-t)=q^2-t\) for \(q\ge5\) an odd
  prime power and \(t=2,4,\ldots,2\lceil q/4\rceil\).
  The odd family gives infinitely many exact values *outside*
  \([r^2-r,r^2+r]\) for every prime power \(r\): take \(q=7^j\).
  The only integer whose window could contain \(q(q-1)-t\) is \(r=q-1\)
  (at \(r=q\) and \(r=q-2\) it lies beyond the window and the bounds are
  monotone), and \(q-1\) is divisible by both 2 and 3. But the construction
  still uses a field of order \(q\), only a bounded distance from \(\sqrt n\).
- **Wu–Sun–Radziszowski**, [Discrete Applied Mathematics (2015)](https://cs.rit.edu/~spr/PUBL/wsr13.pdf),
  Table 2, exact leaf counts
  \(17,18,19,20,26,34,35,36,43\) with corresponding values
  \(22,23,24,25,32,41,42,43,51\). Their \(W_m\) has **\(m\) vertices**;
  use leaf count \(n=m-1\) and the wheel–star equality for \(n\ge6\).
  It is nine cases, not all leaf counts up to 43. Their other larger
  entries are generally intervals, not exact values.
- **Wu–Sun–Zhang–Radziszowski**, [Graphs and Combinatorics (2015)](https://doi.org/10.1007/s00373-014-1504-3),
  give \(f(q^2-2)=q^2+q-1\) for prime powers \(q\ge3\), and by
  wheel–star equality their wheel result gives \(f(q^2+1)=q^2+q+2\)
  for \(q\ge7\), already known for stars from Parsons.
- **Boza v2** supplies the eight missing values up to \(n=38\)
  (at \(27,\ 28\)–\(33,\ 37\)), and reports \(f(67)=76\).
  The latter proof invokes \(f(76)=86\), which I could not locate in
  the cited Wu–Sun–Zhang–Radziszowski theorems. The deficit table
  flags that citation gap rather than treating either equality as independently checked.
  The [April 2026 Radziszowski survey, Table IVa](https://doi.org/10.37236/21)
  marks \(n=39\) as \(46\)–\(47\), and \(f(40)=47,\ f(41)=49\).
  The bound at 39 should not be called exact on Boza's authority
  (the table prints only an upper bound despite the final remark).
  Later [public computational reports](https://quantavane.com/achievements/theorems/erdos-problem-552-r-c4-k1-39-46-and-r-c4-k1-51-59-proved-independently/)
  give \(f(39)=46,\ f(51)=59\) with certificates. A
  [public desk brief](https://lefttosolve.com/p/Erdos552.erdos_552.parts.ii/agent.txt)
  records further recent exact-family and finite-case claims; their upper
  certificates were not replayed for this literature pass, so these are kept
  distinct from journal results. The stated exact families and finite values
  are still at or above \(n+\sqrt n\).

**Conclusion:** The known constructions and exact values do not cover
arbitrary prime-power gaps. The all-\(n\) lower bound limits the possible
rate of negative drift but does not exclude it. The infinite-sequence upper
bounds found do not give an unbounded deficit. Neither direction of
part (ii) is settled by the results checked here.
