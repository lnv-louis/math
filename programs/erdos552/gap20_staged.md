# Nine-sheet voltage lifts via three sheets

Fix a simple quotient on 47 vertices. For each pair of
distinct base vertices, orient its two-step paths from the
same endpoint. A voltage in either $\mathbb Z_9$ or
$\mathbb Z_3\times\mathbb Z_3$ projects onto a residue in
$\mathbb Z_3$, with kernel of size three. To have distinct
full path voltages, at most three paths can take any one
residue. This is equivalent to maximum codegree three in
the 141-vertex intermediate lift: two distinct vertices
in one fiber have no common neighbors, and common neighbors
between different fibers count the paths of the corresponding
residue. The intermediate lift need not itself be $C_4$-free.

`staged_gap20.py` sets the signed voltages on a spanning
forest to zero by changing fiber origins. This fixes all
translation gauge freedom: any further gauge preserving
the forest is constant on each component and acts trivially
on the edges. The first solver enumerates assignments to the
remaining residues, not to auxiliary SAT variables. For a
saturated pair with nine paths every residue occurs exactly
three times, so the sum is zero modulo three.

For a fixed residue assignment, write an edge voltage as
$r+3h$ in the cyclic case, or $(r,h)$ in the product case.
In a path with signed low-digit sum $s$, the cyclic high
digit is the signed high-digit sum plus $\lfloor s/3\rfloor$
modulo three. There is no carry in the product case.
The extension solver requires distinct high digits only
for paths in the same residue class. This is necessary and
sufficient for no four-cycles in the nine-sheet lift of the
simple base. The stage-one and kernel forest gauges are
both valid since every base forest edge can be given full
zero voltage. The joint mode encodes both stages without
committing to a residue assignment first.

Each staged run stores processed residues and the two
extension outcomes next to its base in `*.staged.jsonl`.
It blocks those residue assignments on restart, retries
only unresolved extensions, and does not save learned
clauses. Exhaustion of the residue enumeration is a full
exclusion only if no extension remains unresolved. Any
found lift is checked directly for degree and four-cycles
before its edge list is published to the checkpoint.

The regression checks compare stage one to explicitly
constructed intermediate lifts, and compare the two
extension encodings and their joint versions to exhaustive
high digits. Nine extra switch-annealed bases (seeds 4–12)
all met the cap of nine; together with the original three
they have distinct, nonconstant triangle-count multisets
and hence are pairwise nonisomorphic and noncirculant.

The bounded runs found no first-stage residue: all three
original bases were undecided at about two million conflicts
each, and all nine added bases were undecided at about
500,000 each. No fixed-residue extension was reached.
The joint product-group runs on the original bases were
undecided at about 300,000 conflicts each; the joint cyclic
run on base 2 was undecided at 500,000. Neither voltage
family is excluded on these bases.
