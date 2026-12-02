# Construction screen for deficit two

The [square screen](square_screen.md) gives witnesses of minimum
degree at least 7 at order 64 and 8 at order 81. The
[deletion screen](deletion_screen.md) gives at least 9 at every
order from 100 to 112. These constructions rule out deficit two
at all those orders, without settling whether the deficit is one.

The certificates in deficit_two_witnesses.tsv use the nonzero
pairs of $\mathbb F_q^2$, indexed lexicographically from zero.
Distinct pairs $(x,y),(a,b)$ are adjacent when $xa-yb=1$.
After the indicated deletions, the minimum degree is at least 8
at orders 92–99, at least 10 at orders 134–143 and exactly 11
at order 144. The last certificate rules out deficit two at 144.
For orders 58–60 the verifier constructs the characteristic-two
variant on nonzero pairs in $\mathbb F_8^2$, joining pairs
whose determinant is 1, and deletes the first $63-N$ vertices.
The remaining minimum degree is at least 7.

Run **python3 verify_deficit_two_screen.py** to check the
deletions and combine them with the retained census,
certificates and published families. The combined bounds rule
out deficit two at every order through 183. The first order
not covered by this screen is 184; this is not an upper bound
on $\mu(184)$.
