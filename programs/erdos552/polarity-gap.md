# Erdős 552(ii): obstruction to deleting vertices from nearby polarity graphs

Let \(n\) count star leaves. A \(C_4\)-free graph of order \(m\) witnesses
\(R(C_4,K_{1,n})>m\) exactly when its minimum degree is at least \(m-n\).
The negation asks for such graphs on \(m=\lfloor n+\sqrt n-C\rfloor\)
for some fixed \(C>0\) and all large \(n\).

## Spectral constraint on induced projective-polarity subgraphs

Let \(A\) be the symmetric point-polar-line incidence matrix of any
polarity of a projective plane of order \(q\), retaining absolute-point
loops, and let \(v=q^2+q+1\). Each row sums to \(q+1\); distinct rows
intersect in precisely one entry. Thus \(A^2=qI+J\). For a nonempty
retained set \(S\) of size \(m\), decompose its indicator as
\(1_S=(m/v)1+x\), with \(x\perp1\) and
\(\|x\|^2=m(1-m/v)\). On \(1^\perp\), the norm of \(A\) is
\(\sqrt q\), so after dropping loops the induced graph has

\[
\delta \le m^{-1}1_S^\top A1_S
\le (q+1)\frac{m}{v}+\sqrt q(1-m/v)
=q+1-\alpha(v-m),\qquad
\alpha=\frac{q+1-\sqrt q}{v}.
\]

Write \(k=\sqrt m\). Necessarily \(q>k-1\) since \(m\le v<(q+1)^2\).
For \(k\le q\le2k\) and \(q\ge64\),
\[
k-\delta\ge(q-k)(\alpha(q+k)-1)+\alpha(q+1)-1
\ge (q-k)/4-1.
\]
Indeed, \(q\alpha=1-1/v-q^{3/2}/v\ge1-1/v-1/\sqrt q\);
multiplying by \(1+k/q\ge3/2\) gives \(\alpha(q+k)-1\ge1/4\).
In the other range, \(2k\le q\le m/16\), the spectral bound gives
\[
\delta\le m/q+\sqrt q\le 3k/4.
\]
Consequently, for fixed \(D\ge0\) and sufficiently large \(m\), any
induced witness with \(\delta\ge\sqrt m-D\) in a polarity plane of
order \(q\le m/16\) requires
\[
k-1<q\le k+4(D+1).
\]

## Prime-power gaps force this method to miss infinitely many leaf counts

For \(n=L^2\) and fixed \(C>0\), use \(m=\lfloor L^2+L-C\rfloor\).
For large \(L\), \(L\le k<L+1\) and \(k-(m-n)<C+2\).
Therefore any induced polarity-graph witness of this order whose
parent has \(q\le m/16\) must have integer \(q\) in
\([L,L+\lceil4(C+3)+1\rceil]\).
Prime powers do not hit all such windows: choose pairwise distinct
primes \(a_i,b_i\) and solve \(L\equiv-i\pmod{a_i b_i}\)
for all offsets \(i\) in the window. Infinitely many positive \(L\)
satisfy these congruences, and each \(L+i\) has at least two distinct
prime divisors. So ordinary prime-power polarity graphs followed by
arbitrary induced deletion in this size range cannot give the full
negation. This does not exclude much larger parent planes,
non-prime-power planes should they exist, or constructions that
add or rearrange edges.

## Positive range: tangent-line deletions

In the Desarguesian plane use the polarity from
\(B((x,y,z),(a,b,c))=xc+yb+za\). The absolute pole \(P=[1:0:0]\)
has polar line \(z=0\). Delete \(t\) points on this line including
\(P\), with \(1\le t\le q+1\). Every survivor has at most one
deleted neighbor, because its polar line differs from \(P\)'s, and
its original loopless degree was at least \(q\). This gives a
\(C_4\)-free graph of order \(q^2+q+1-t\) and minimum degree at least
\(q-1\), hence \(R(C_4,K_{1,n})\ge n+q\) for
\(q^2-q+1\le n\le q^2+1\). The stronger full-plane witness at the
upper endpoint gives \(R(C_4,K_{1,q^2+1})\ge q^2+q+2\).

The proofs apply to prime powers. Run python3 polarity_check.py to
check the incidence identity and tangent-deletion certificates on
prime examples and the spectral bound exhaustively at \(q=2,3\).
For published values and the classical prime-gap lower bound see
[the problem bibliography](https://www.erdosproblems.com/552).
