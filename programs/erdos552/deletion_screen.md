# Construction screen when the square root is 10 or 12

| Orders | Certified lower bound on $\mu(N)$ | Deficit at most |
|---|---:|---:|
| 100–112 | 9 | 1 |
| 113–120 | 10 | 0 |
| 144 | 10 | 2 |
| 145–158 | 11 | 1 |
| 159–168 | 12 | 0 |

Thus deficit one is **not ruled out** by this screen at 100–112
and 144–158. Deficit two is not ruled out at 144 alone. These are
lower bounds on minimum degree, not upper bounds or claims that
any of the remaining candidates actually has a deficit.
The [expanded deficit-two screen](deficit_two_screen.md)
improves the bound at 144 to $\mu(144)\ge11$.

Every row comes from induced deletion in $\Gamma_{11}$,
$\Gamma_{13}$, or the orthogonal polarity graph over $\mathbb F_{13}$.
To find deletion lists, use one Boolean per host vertex, a
cardinality constraint on the deleted set, and forbid any
surviving vertex of degree $k$ from losing $k-d+1$ neighbors when
seeking minimum degree $d$. A failed or budget-limited restriction
to one host gives no upper bound for arbitrary graphs, and no such
solver status is used by the verifier.

Run **python3 verify_deletion_screen.py**. It rebuilds the hosts,
checks $C_4$-freeness by codegrees, and verifies the orders and
minimum degrees of all deletion lists without a solver or network.
The witnesses can be extended to saturated graphs without lowering
their minimum degrees.
