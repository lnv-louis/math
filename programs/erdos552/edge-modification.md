# Exact scope of the polarity spectral obstruction

Let \(S\) consist of \(N>0\) points of a projective plane of order \(q\)
with a polarity. Write \(v=q^2+q+1\) and
\[
B(q,N)=(q+1)N/v+\sqrt q(1-N/v).
\]
In the looped polarity graph, the incidence identity \(A^2=qI+J\)
gives \(1_S^{\mathsf T} A1_S\le NB(q,N)\).
Let \(L\) count absolute points in \(S\), and let \(r\) old nonloop
edges of the induced simple graph be removed and \(a\) new edges
between points in \(S\) be added. The edited graph \(H\) satisfies
\[
\delta(H)\le \frac{2e(H)}N
=\frac{1_S^{\mathsf T}A1_S-L-2r+2a}{N}
\le B(q,N)-\frac{L+2r-2a}{N}.
\]

**Deleting edges cannot improve the construction.** In this case the
induced graph on the same points is already \(C_4\)-free and has
degree at least as large at every vertex. This covers edge deletion
before or after the vertex deletion, for every \(q\). In particular
the earlier exclusion of \(q\) outside a bounded window about
\(\sqrt N\), for parent orders \(q\le N/16\), applies unchanged.
The exact necessary budget for the degree target \(\sqrt N-D\) is
\[
r\le a+\tfrac12\big[N(B(q,N)-\sqrt N+D)-L\big].
\]
Degree deficits may make this budget unattainable.

**Even edits with no net gain in edges obey the same spectral upper
bound.** Degree balancing can improve a particular seed's minimum
degree without changing the number of edges, but cannot cross the
spectral average-degree ceiling. Thus even rewiring cannot evade
the prime-power-gap argument unless it gains at least
\(\tfrac N2(\sqrt N-D-B(q,N))+\tfrac L2\) nonloop edges whenever the
right-hand side is positive. For \(q\ge\sqrt N\), the earlier proof
gives \(\sqrt N-B(q,N)\ge(q-\sqrt N)/4-1\) when
\(64\le q\le 2\sqrt N\). So the necessary net gain in that range is
at least \(\tfrac N2((q-\sqrt N)/4-1-D)+L/2\).
This does not rule out such additions, or very large parent orders
beyond the range of the previous gap argument.
