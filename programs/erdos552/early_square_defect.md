# Defect bounds at the first offsets above a square

Let $N=d^2+j$, $0\le j\le d$, and suppose a $C_4$-free graph
has minimum degree at least $k$, where $k$ is $d$ or $d-1$ and
$d\ge8$. Write $x_v=\deg(v)-k$, $S=\sum_v x_v$,
$r=N-1-k(k-1)$, and let $D$ be the defect adjacency matrix
(pairs without a common neighbor). Then

$$
\deg_D(v)=r-(k-1)x_v-\sum_{w\sim v}x_w,\qquad
2|E(D)|=Nr-(2k-1)S-\sum_v x_v^2.
$$

The local slack is $r=d+j-1$ at $k=d$ and $r=3d+j-3$ at
$k=d-1$. Nonnegativity bounds the excess at any vertex by
$\lfloor r/(k-1)\rfloor$. At $k=d$, degree $d+2$ can occur
only at $j\ge d-1$, and such a vertex has neighboring excess
at most $j-d+1$. At $k=d-1$, degree is at most $d+3$;
degree $d+3$ needs $j\ge d-5$, and its neighboring excess is
at most $j-d+5$. Thus allowing one degree less roughly triples
the slack at the square, but it does not allow unbounded
degree excess.

## An irregular spectral bound

Let $A$ be the graph adjacency matrix, $X=\operatorname{diag}(x_v)$,
$P=I-J/N$, and $M=X-D$. Then $A^2=(k-1)I+J+M$ and
$\|M\|_F^2=Nr-(2k-1)S$. Let $\theta_1,\ldots,\theta_{N-1}$
be the eigenvalues of $PA^2P$ on the orthogonal complement of
the all-ones vector. They are the squared singular values of
$A$ restricted to that domain, not squared nonprincipal
adjacency eigenvalues unless $G$ is regular. Put
$b=M\mathbf1$, so $b_v=(A\deg)_v-(N-1+k)$, where $\deg$ is
the vector of graph degrees. Orthogonal projection gives the
exact second moment

$$
\sum_{i=1}^{N-1}(\theta_i-(k-1))^2
=\|PMP\|_F^2
=Nr-(2k-1)S-\frac{2}{N}\|b\|^2+
  \frac{(\mathbf1^\mathsf{T}b)^2}{N^2}.
$$

For the last equality, expand $P=I-J/N$ inside the trace of
$PMPM$. In particular, the number of $\theta_i$ deviating by
at least $\varepsilon(k-1)$ is at most
$[Nr-(2k-1)S]/[\varepsilon^2(k-1)^2]$. For fixed
$\varepsilon>0$ this is $O(N/d)$ at **both** thresholds. It
gives concentration, not equality or a discrete plane spectrum.
The corresponding irregular Laplacian identity is
$L_D=A^2-J+\operatorname{diag}(N\mathbf1-A\deg)$.
Only in the regular case does the diagonal become a constant
shift, so the regular commutation and spanning-tree arguments
do not extend directly.

## Why Bruck–Ryser does not apply without a completion theorem

Even though a polarity completion of order $d$ would require
a projective plane of that order, the [order-36–42
certificates](degree_six.md) have minimum degree six at every
offset in the early window with $d=6$, where Bruck–Ryser
forbids a plane of order six. This excludes a universal
completion theorem, even at minimum degree $d$.

For order $d-1$, a direct incidence completion retaining all
the original vertices on each side is impossible by size:
$(d-1)^2+(d-1)+1<N$. A quotient or other extraction would
need new hypotheses. In fact there are infinitely many
degree-$d$ examples in this window for which an order-$(d-1)$
plane does not exist. Take $d=3^{5m}$ for odd $m$ with $11\nmid m$.
Then $d-1\equiv2\pmod4$, and $11$ divides $d-1$ exactly once:
$3^5=1+22$ and $(1+22)^m-1\equiv22m\pmod{121}$.
Thus $d-1$ is not a sum of two squares. Nevertheless Parsons's
prime-power witness at $N=d^2+d$ has minimum degree $d$.
This does not exclude a more selective plane extraction on
other families, but neither the local slack nor the second
moment provides one. No upper bound of deficit one or two
at new orders follows here.

Run **python3 verify_early_square_defect.py** to check the
identities on stored witnesses and validate the full forbidden
order-six window.
