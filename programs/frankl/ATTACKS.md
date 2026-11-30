# Attack lines

| ID | Status | Test |
| --- | --- | --- |
| F1 | Killed | For some element `i` and member `S` containing it, can `X ↦ X ∪ S` inject the avoiding fiber into the containing fiber? Test above the small-family threshold with a triple and no smaller nonempty members. [Result](RESULTS.md) and [graveyard](GRAVEYARD.md). |
| F2 | Open | Allow a different containing row for each avoiding row. Use the bipartite inclusion graph and seek an element whose avoiding fiber admits a matching; search for a family with a Hall-deficient subset for every element before trying a proof. F1's witness does not kill this. |
| F3 | Open | Compare independent and global couplings on exact union-closed families. Compute union multiplicities and search for families that defeat a proposed gain inequality before attempting to formalize it. Use the product-law and protocol-specific barriers in the [literature](LITERATURE.md) as controls, not as barriers for all couplings. |

Continue with F2: record either explicit Hall-deficient subsets for a new
witness, or the smallest observed slack and the structural assumptions needed
to prove a Hall bound. Finite non-findings are not evidence of a general proof.
