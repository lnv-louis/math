# Screening orders against known lower constructions

Write $r(s)=R(C_4,K_{1,s})$, with $s$ counting leaves. A lower bound
$r(s)\ge M+1$ gives a $C_4$-free witness of order $M$ and minimum
degree at least $M-s$. On any order $N\le M$, induced deletion loses
at most $M-N$ neighbors per surviving vertex, so $\mu(N)\ge N-s$.
The resulting screen takes the maximum over the families below; it
is not an assertion that no other published construction is better.

| Source | Host orders $M$ | Degree at least |
|---|---|---:|
| [Parsons](https://doi.org/10.1090/S0002-9947-1975-0396317-X), all prime powers $q$ | $q^2+q$ and $q^2+q+1$ | $q$ |
| Parsons, even $q$; see [Zhang–Chen–Cheng, Thm. 3](https://doi.org/10.1016/j.disc.2016.12.005) | $q^2+q-t$, $1\le t\le q+1$, $t\ne q$ | $q$ |
| [Characteristic-two deletion](near_polarity.md), even $q$ | $q^2+1$ | $q$ |
| [Zhang–Chen–Cheng, Thm. 4](https://doi.org/10.1016/j.disc.2016.12.005), odd $q$ | $q^2+q-t$, $1\le t\le 2\lceil q/4\rceil$, $t\ne2\lceil q/4\rceil-1$ | $q$ |
| [Monte Carmelo, Thm. 1](https://doi.org/10.1016/j.disc.2007.07.022), odd $q$ | $s+q-1$, $q^2-q+1\le s\le q^2-1$ | $q-1$ |
| [Zhang–Chen–Cheng, §2 and Thms. 6–7](https://doi.org/10.1016/j.ffa.2016.11.012) | $\Gamma_q$ at $q^2-1$; $q^2-q+t$ for even $q\ge4$, $t=-2,0,1$; $q^2-t-1$ for odd $q\ge5$, $t=2,4,\ldots,2\lceil q/4\rceil$ | $q-1$ |

In $\Gamma_q$, a vertex is a nonzero vector $u$ over $\mathbb F_q$,
and the adjacency equation $u_1v_1-u_2v_2=1$ has $q$ solutions $v$,
none zero. Dropping a possible loop leaves degree at least $q-1$.
The $q^2+q$ witness comes from Parsons's exact $r(q^2)$ and is
included independently of the larger $q^2+q+1$ witness.

Run **python3 construction_screen.py 22 23 24 31 32 33 34 35**,
or pass any other list of orders. Only $q\le\lfloor\sqrt N\rfloor+2$
need be tried: the smallest star parameter in each row is at least
$(q-1)^2-2$, which is above $N$ for larger $q$. When the computed
lower bound reaches $\lfloor\sqrt N\rfloor-1$, deficit two is ruled
out there. A lower result is not evidence of deficit two: the
[exact small-window table](late_windows.md) contains witnesses well
above the construction screen on several orders. The script prints
these exact values separately when they are available.

For example, let $q=d+1\ge5$ be an odd prime power and
$L=2\lceil q/4\rceil$. The $\Gamma_q$ family gives $\mu(N)\ge d$ at
$N=q^2-1,q^2-3,\ldots,q^2-L-1$, and deleting one additional vertex
fills all the gaps with $\mu(N)\ge d-1$. Thus the top $L+1$ orders
below $q^2$ cannot have deficit two, even though they are in the
late window. The formulas leave orders for which neither nearby
prime power supplies such a certificate; those are candidates, not
upper bounds.
