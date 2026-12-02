# Spectral blocks at odd square order

Suppose a $C_4$-free graph has order $d^2$ and minimum degree $d$,
with $d\ge3$ odd. Let $H$ be the $h$ vertices of degree $d+1$, and
$L$ the other vertices. By the [square-order count](structure.md),
$H$ is independent and every member of $H$ has defect degree zero.
By handshaking $h$ is odd. Write $B$ for the $H$-by-$L$ adjacency
block and $C$ for the adjacency matrix of $G[L]$, so

$$
 A=\begin{pmatrix}0&B\\B^\mathsf T&C\end{pmatrix},\qquad
 BB^\mathsf T=dI+J,\qquad BC=J .
$$

The last two identities follow by counting common neighbors
for pairs with an endpoint in $H$. In particular, $B^\mathsf T$
injects $\mathbf 1_H^\perp$ into the kernel of $C$. On the
$2(h-1)$-dimensional subspace of vectors
$(x,B^\mathsf T y)$, with $x,y\perp\mathbf 1_H$, the operator $A$
acts as $(x,y)\mapsto(dy,x)$. Thus $+\sqrt d$ and $-\sqrt d$ each
have multiplicity at least $h-1$. The adjacency matrix of $D[L]$
acts as $-I$ on $B^\mathsf T\mathbf 1_H^\perp$: its matrix is
$(d-1)I+J-C^2-B^\mathsf TB$, and those vectors have coordinate sum
zero since each row of $B$ sums to $d+1$.

Let $r=B^\mathsf T\mathbf 1_H$. Then $C\mathbf 1_L=d\mathbf 1_L-r$
and $Cr=h\mathbf 1_L$. The vectors $\mathbf 1_L,r$ are independent:
if all entries of $r$ were the same integer $a$, then $h=a(d-a)$
would be even. The characteristic polynomial of $C$ on their span
is $x^2-dx+h$. Reality of the eigenvalues forces $4h\le d^2-1$.
This does not improve the earlier pair-count bound on $h$.

The space in the full graph spanned by $(\mathbf 1_H,0)$,
$(0,\mathbf 1_L)$, and $(0,r)$ is also invariant. On this basis,
$A$ has columns $(0,0,1)^\mathsf T$, $(d+1,d,-1)^\mathsf T$,
and $(d+h,h,0)^\mathsf T$. Its characteristic polynomial is
$x^3-dx^2-dx+d^2-h$. This space is orthogonal to the contrast
subspace above. Consequently

$$
 (x^2-d)^{h-1}(x^3-dx^2-dx+d^2-h)\quad\text{divides }\chi_A(x)
 \ \text{in }\mathbb Z[x].
$$

These are necessary spectral factors, not an exclusion of odd
squares. In particular the contrast eigenvalues already come in
opposite pairs, so their irrationality cannot supply a trace
contradiction. The common-neighbor block identities and contrast
action are checked by **python3 verify_offsets.py** on two independent
defect-free vertices in a polarity graph, where the nonconstant low
degrees enter the diagonal of the defect identity. The census has no
odd-square witness with $d\ge3$ and $\delta=d$, so it cannot test
the square-specific cubic on such a witness.
