# Defect components of regular near-square graphs

Let $G$ be a simple $d$-regular $C_4$-free graph on $N$ vertices, $d\ge2$.
Let $A$ be its adjacency matrix, and $D$ the adjacency matrix of the
graph joining distinct pairs with no common neighbor in $G$. As in
[the two-path count](structure.md), $D$ is $r$-regular with
$r=N-1-d(d-1)$, and $A^2=(d-1)I+J-D$. Thus $A$ commutes with $D$.

**Component quotient.** Let $s_i$ be the orders of the $c$ components
of $D$. The space of vectors constant on each component is exactly
the $r$-eigenspace of $D$, so it is invariant under $A$. In particular
the components give an equitable partition of $G$. Write $B_{ij}$ for
the number of $G$-neighbors a vertex of component $i$ has in component
$j$. On this space the two-path identity reads

$$
B^2=(d^2-N)I+\mathbf 1s^\mathsf{T}.
$$

The matrix $B$ is self-adjoint for the inner product weighted by
$s_i$. It acts by $d$ on constants, and on their complement its
eigenvalues square to $d^2-N$. Hence:

- If $N>d^2$, then $D$ is connected. In fact its Laplacian has second
  eigenvalue at least $N-d^2$, since on $\mathbf 1^\perp$ it equals
  $A^2+(N-d^2)I$.
- If $N<d^2$ and $d^2-N$ is not an integer square, then $c$ is odd.
  The roots $\pm\sqrt{d^2-N}$ have equal multiplicities since the
  characteristic polynomial of the integer matrix $B$ is rational.
- If $N=d^2$, then $B=\mathbf 1s^\mathsf{T}/d$: every component order
  is a multiple of $d$. A component of order $d$ would be $K_d$,
  with $G$ inducing a perfect matching on it (since $B_{ii}=1$).
  Thus $d$ would be even. But each vertex in that component would
  have exactly one incident $G$-edge not in a triangle, namely its
  matching edge. At every vertex, triangle edges occur in pairs,
  since its induced neighborhood is a matching. This would make
  $d$ odd, a contradiction. Thus all component orders are at least
  $2d$. In particular the defect graph cannot be a union of $d$
  cliques of order $d$.

At square order a strongly regular defect graph is also impossible.
If connected, its diameter is at most two, so its order is at most
$1+(d-1)^2<d^2$. If disconnected, strong regularity forces every
component to be a clique: the common-neighbor parameter for nonedges
is zero by considering vertices in different components.

**Spanning-tree restriction at square order.** Let $\tau_i$ count
the spanning trees of component $i$. If $N=d^2$, then
$A^2=L_D+J$ for the defect Laplacian $L_D$. The eigenvalue of $A^2$
on constants is $d^2$, and on $\mathbf 1^\perp$ it has the Laplacian
spectrum with one zero removed. The product of nonzero eigenvalues
of $A^2$ is an integer square: it is the square of the product of
the nonzero eigenvalues of the integer matrix $A$, which up to sign
is a coefficient of its characteristic polynomial. By the
matrix-tree theorem this product is $d^2\prod_i(s_i\tau_i)$.
Consequently $\prod_i(s_i\tau_i)$ is a perfect square, and if $D$ is
connected then $\tau(D)$ must be a perfect square.

**Spectral moments.** Writing $\lambda_i$ for the $A$-eigenvalues
with $\lambda_1=d$, the two-path count gives
$\operatorname{tr} A^2=Nd$ and $\operatorname{tr} A^4=Nd(2d-1)$:
in the sum of squared entries of $A^2$, each off-diagonal entry is
zero or one, and their sum is $Nd(d-1)$. Also,

$$
\sum_{i=2}^N \big(\lambda_i^2-(d-1)\big)^2=Nr-r^2.
$$

The left-hand quantities inside the squares are the negatives of
the simultaneous $D$-eigenvalues on $\mathbf 1^\perp$; their squares
sum to $\operatorname{tr}D^2-r^2$. Dividing by $d-1$ gives an
upper bound on $\sum_{i=2}^N(|\lambda_i|-\sqrt{d-1})^2$. For
$N=d^2+O(d)$ this gives bounded mean squared deviations of the
nonprincipal magnitudes from $\sqrt{d-1}$, not exact eigenvalues.

**Checks and scope.** Run **python3 verify_spectral.py** from this
directory. The order-16 witness has two defect components of order
8, each with 392 spanning trees, and quotient entries all equal to
2. The 16-vertex cubic 8-prism has 150528 spanning trees, a
nonsquare, so it cannot occur as the defect graph at that order.
The connected and disconnected alternatives in the component
criterion do not exclude all possible defect graphs. In particular
these restrictions do not prove a positive deficit at infinitely
many orders.
