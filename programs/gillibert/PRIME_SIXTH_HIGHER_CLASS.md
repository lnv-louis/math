# G27 — Higher-class deletion lifts at order `p⁶`

For odd primes, **all essential deletions of index `p²` lift**, including
those with nontrivial core left by [G26](ORDER64.md#higher-class-groups-of-odd-order-p⁶).
The remaining nonnormal deletions have index `p³` or `p⁴` and a core
quotient of class at least three. We give a uniform index-`p⁴` lift
for one such family, and replay finite certificates at order 729.
The general higher-class order-`p⁶` problem is not closed.

## Deletion rows

Use [G19's deletion mixing](PRIME_FOURTH_CLASS_TWO.md#deletion-lift-mixing)
as in G26. If the colors left by deleting `c` generate a proper
subgroup `H`, a block starting at `g` is an inside Hamiltonian path
translated over the left coset `gH`. If its endpoint before translation
is `δ`, a signed join gives the next start `gδc^η`. Once every coset
has been covered, omit the final join. For each fixed inside profile
this uses exactly `[G:H]−1` edges of color `c`. At size `h=|H|`
the bound `k≤(h+1)/2` gives the required strict deficit in color `c`.

A connected deletion uses induction in the number of colors. Normal
deletions lift by consecutive cosets; those with `|H|=p` are handled
by the sparse two-color mixture from G26. All proper subgroups are
fair by G17–G24. Below, endpoint constraints on a *family* mean that
every path in the family satisfies the constraint.

## A character-sensitive family at order `p⁴`

Given a nonzero character `λ:H→F_p` on a group of order `p⁴`,
every connected Cayley graph on `H` has a fair family with
`λ`-nonzero endpoints (paths are taken to start at the identity).
For class at most two use [G21's Property (E)](CLASS_TWO.md#the-endpoint-condition-propagates):
the commutator subgroup is cyclic by G19.

For maximal class, use [G20](PRIME_FOURTH_MAXIMAL.md) with the same
deletion induction, retaining the endpoint constraint:

- For an essential deletion to size `p`, each generating pair `a,c`
  admits the two directed sparse cycles from G20. Cut both on a color
  with nonzero `λ`: one exists since the pair generates, and both
  cycles use both colors since the group is not cyclic. The endpoint
  displacement is the inverse of the cut letter. If `n=p⁴`, the
  resulting sparse color fraction is at most
  `(p³+p²+p)/(n−1) < 1/(p−1) ≤ 2/(p+1)`, even if the removed
  edge has the other color. The dense `c` fraction is greater
  than `1/2` by the same bound with the colors swapped. Mix as in G20.
- For any other essential deletion, if `λ` is nonzero on the inside
  subgroup, choose the inside paths to be nonzero for *both* the
  character and G20's lift constraint when needed. More precisely,
  the lift constraint is only used for index `p²`; in maximal class
  G20 requires `δ∉D=H'`, with the inside subgroup projecting to a
  line in `H/D`. Since `λ` kills `D`, this condition already gives
  `λ(δ)≠0` in that case. For the normal lift use G21 on the inside
  subgroup for `λ`. Choose the last block or its translated reverse,
  independently of the joins, so the full endpoint has nonzero
  `λ`: the two values differ by `2λ(δ)`.
- If `λ` vanishes on the inside subgroup, it detects the final signed
  join phase. This is `−1` modulo `p` for positive sweeps, `1`
  for G20's linear splice (omit the final negative join), and `4`
  for the exceptional characteristic-five quadratic word.

Connected deletions use the constrained induction hypothesis. The
mixture of these deletion rows does not change the endpoint condition.

## Index `p²`: all cores

Assume `H` nonnormal of order `p⁴` in `G=⟨H,c⟩` of order `p⁶`.
Use the [G22 index-`p²` coordinates](PRIME_FIFTH_HIGHER_CLASS.md#all-lifts-at-index-p²).
For a maximal subgroup `M≥H` and the core `K` of `H`, the
quotient `A=M/K` is elementary abelian of dimension `d≤min(5,p)`.
Write `T` for conjugation by `c` and `L:A→F_p` for a linear form
with kernel `H/K`. The intersection of the kernels of all `LT^j`
is zero. A positive sweep with displacement `δ_j` at phase `j`
has stride at phase `i` equal to

```text
L(c^p) + Σ_j L(T^(j−i) δ_j).
```

For `d≤3`, the character-sensitive family above, for a nonzero
character pulled back from `H/K`, gives an endpoint `δ` nonzero
in `A`. Then `f(t)=L(T^t δ)` is linear or quadratic and not
identically zero. G22's signed linear splice or quadratic sweep
works, including at `p=3`.

For `d=5`, use G26's core-free quartic lift. For `d=4`, the
core has order `p`, `H/K≅F_p³`, and `p≥5`. Now `H`
has class at most two with cyclic commutator, since `H'≤K`.
For each G21 ordered-prefix profile we show that its displacements
in `A` include an affine line `δ+F_p v` with `v≠0`.
Let `U` be the last proper prefix subgroup of `H), so
`⟨U,s⟩=H` for the last enlarging color `s`. Its projection
in `H/K` has rank at least two.

- If `U◁H`, take a path with nonzero projected displacement in
  `U` by Property (E). The cyclic quotient has at least `p`
  cosets. Independently reversing copies of the block keeps the
  coset starts in their prescribed cosets and changes the projected
  endpoint by multiples of twice that displacement. All residues occur.
- Otherwise `H'=K`, `U∩K=1`, and `U≅F_p²` (a complement
  to all of `K` would centralize it and make `H` abelian).
  In the G21 cyclic-defect coordinates for this *inside* lift,
  the block choice affects the coset only through the surjective
  commutator map `B:U→K≅F_p`. If `a,b` are the first
  two independent colors in the prefix of `U`, its endpoints
  include `±b+F_p a`, by varying the orientations of its
  `p` line blocks. If `B(a)=0`, use the free `a` coordinate
  in the last block. If `B(a)≠0`, for each prescribed `B`-value
  the two signs of `b) give available displacements differing by
  `2v`, where `v=b-(B(b)/B(a))a≠0`. Use either choice
  independently in the `p²` blocks: the same G21 coset trace
  is obtained, and the endpoint shifts add in the abelian
  quotient `H/K`. Again all residues occur.

Use this affine line in the outer positive sweep. With every
`δ_j=δ`, the stride is constant across `i` by reindexing.
The nonzero polynomial `g(t)=L(T^t v)` has degree `e≤3`.
At phases `j=0,…,e`, add to `δ` a common multiple of the
signed binomial coefficients of the `e`th forward difference,
times `v`. This adds the same constant at each phase, since
the difference of `g` is `e!` times its leading coefficient.
As `e<p`, select the multiple to make the stride 1. Repeat
the sweep `p` times to cover the cosets.

## Larger index with a class-two core quotient

For `|H|=p²` or `p³`, the inside group has cyclic commutator
and hence Property (E). Let `Q=G/K`. If `Q` has class at most
two, then `K≠1` since `G` has higher class. As in G21, the
relative defect `W=Q'/(Q'∩(H/K))` is a quotient of `H/K`
and `|Q|≥p|W|²`. Thus `|W|≤p²`. The G21 cyclic and
[G25 elementary rank-two](PRIME_SIXTH_CLASS_TWO.md) sweeps
need only Property (E) on the prescribed inside profiles, which
descends through projection of the displacements. Run these sweeps
on the unchanged coset set and use original inside paths as blocks.

## An index-`p⁴` family: the unitriangular group

Take `G=UT₄(F_p)` (SmallGroup(729,307) at `p=3`),
`H=⟨1+E₁₂,1+E₃₄⟩` and `c=1+E₂₃`. The two colors of any ordered-prefix profile on
`H≅F_p²` that enlarge the prefix are a basis `a,b`, and
the profile admits endpoint `x a+ε b` for every `x∈F_p`
and `ε=±1`. Indeed, traverse the `p` cosets of the first
line with joins all of one sign; freely orient the line blocks.

Write `G=N⋊H`, where `N≅F_p⁴` consists of the four
entries in rows 1,2 and columns 3,4. Left cosets of `H`
are identified with `N`. Conjugating `c` by a complement
element in standard coordinates `(u,v)` gives the vector
`(1,u,-v,-uv)` in a compatible ordering of those four entries.
Changing linear coordinates to the basis `a,b` of the complement,
the vector is `(1,x,y,Q(x,y))`, with `Q=A x²+B xy+C y²`
a product of two independent linear forms, up to a nonzero
scalar. In particular if `A=0` then `B≠0`.

At each transition choose the endpoint's `b`-sign equal
to the join sign `η`; its free `a` coordinate allows any
new `x`. The complement's new `y` equals the first coordinate
`t` of the next coset, since both advance by `η`. The
new coset is obtained by adding `η(1,x,t+η,Q(x,t+η))`
to the old coset. Write `v` for its third coordinate. In
`(t,v-t(t+1)/2)` the positive and negative joins add `(1,0)`
and `(-1,1)` respectively. Thus `(+^{p-1} -)^p` is
a coarse cycle of length `p²` visiting all coarse states:
the level advances once in each run and the phases in that
level are distinct. At each positive position within the
run, its new phase takes all values as the runs vary, since
the run start phase advances by `p-2`.

In the other two coordinates, set `x=0` except at one
positive slot, where `x=1`. The entire coarse cycle then
has fine drift `U=(1,U₂)`. Modify only a different positive
slot of new phase `t'`, making its `x=d≠0`. The extra
drift is `V=(d,A d²+B t'd)`. If `A≠0`, vary `d`
to make the slope unequal to `U₂`. If `A=0`, choose
`t'` to do so: every phase occurs at `p-1≥2` positive
slots, and `B≠0`. Thus `U,V` form a basis of the fine plane.

Run `p` batches of `p` coarse cycles, modifying the last
cycle in each batch. Cycle `k` of batch `j` starts at
`kU+jV` in the fine plane. At each fixed coarse state,
the fine coordinate has the same base offset in every cycle,
with an extra `V` only when `k=p-1` and the modified slot
has already passed. For each `k`, either `j` or `j+1`
runs through the whole field. This visits all `p⁴` cosets;
omit the last join. Hence this deletion row lifts for every
generating set on the specified `H`.

This example also rules out copying just one endpoint and its
reverse: if the only displacements are `±(a₀,b₀)` in standard
complement coordinates, conjugates of `c` encountered by a
walk have first off-axis coordinates proportional to
`(a₀,-b₀)`. Their span in `N` has dimension at most three,
so at most `p³` of the `p⁴` cosets are reachable. Nor can
a fixed word of just `p` transitions be repeated to cover
these cosets. The return product has order dividing 9 if
`p=3`, or dividing `p` otherwise, by `(1+X)^{p^r}=1+X^{p^r}`
and `X⁴=0`. The number of distinct starts of a repeated
word is at most its length times the order of its return product.

## Order 729 certificate scope

GAP exports one representative of each automorphism orbit of
`(H,{c,c⁻¹})` with `H` nonnormal of order 9, 27 or 81 and
`[G:HΦ(G)]=3`. This is exactly the Frattini criterion
for adjoining `c∉HΦ(G)` to generate `G`. Index 9 is
handled by the theorem above.

For each remaining pair, the checker builds endpoint sets
for all ordered inside prefixes. Redundant colors may be
omitted from each order because a saturated prefix gains
no edges of a color that leaves its span unchanged. At
every proper enlargement the computed endpoints come from
actual blocks with the specified prefix counts. Identical
`(span,endpoints)` states are deduplicated; all subsequent
choices depend only on those two data. Thus if every endpoint
set of a pair has a verified sweep, [G21's prefix polytope](CLASS_TWO.md#from-prefix-paths-to-fairness)
supplies a fair inside mixture for **every** inside generating
set, and the sweeps supply the deletion row. A missing word
means only that this bounded search did not find one.

The inventory contains all 360 higher-class groups (282 of class
three, 71 of class four, seven of class five). There are 10,624
index-nine orbits handled by the index-`p²` theorem and 649
larger-index orbits handled by the class-two core quotient rule.
For the other orbits:

| Index | Replayed profile sweeps | Profiles without a word |
| --- | ---: | ---: |
| 27 | 137,092 | 14,958 |
| 81 | 787 | 1,721 |

All required profiles are covered in 1,708 additional pair
orbits; 1,920 pair orbits have at least one gap. In total this
settles **153** of the 360 higher-class groups. The count is a
certified lower bound, not a claim that the other groups admit
no fair traversal or even no saturated-profile sweep.

Reproduce the recorded order-729 counts with GAP 4.11.1, SmallGrp
1.4.1 and Python 3 with pynauty (used by shared census utilities):

```sh
cd programs/gillibert
gap -q -b -T -c 'Read("order729_groups.g");; SizeScreen([4096,1000]);; ExportOrder729(1,504);; QUIT;' > "$HOME/order729-groups.json"
python3 order729_census.py "$HOME/order729-groups.json" order729_certificates.jsonl.gz --complete --jobs 4
```

The [compressed JSON lines](order729_certificates.jsonl.gz) contain
`[SmallGroup ID, certificates]` records. Each key is the zero-based
`row:profile` index. A word encodes displacements by their positions
in the candidate set and join signs; a `null` records a gap. The
replay checks word length, admissible displacements and all left
cosets. The optional C oracle is only for search and is not involved
in verification:

```sh
cc -O3 -shared -fPIC order729_search.c -o "$HOME/order729-oracle.so"
python3 order729_census.py "$HOME/order729-groups.json" "$HOME/order729-search.jsonl.gz" \
  --complete --jobs 4 --oracle "$HOME/order729-oracle.so" --effort 12000
```

The GAP census and certificate replay are not formalized.
[PrimeSixthHigherClass.lean](PrimeSixthHigherClass.lean)
checks the characteristic-five phase, fiber switches, cubic drift,
unitriangular step identities and the periodic-word bound.

## G28 — Portable order-729 certificates: 358 of 360

At G28, for **358 of the 360** higher-class groups of order 729, every
exported row was covered by an applicable G27 rule or by replayed
sweeps: all 282 groups of class three, 69 of the 71 of class four and
all seven of class five. This supersedes the count 153 above. The two
groups left open at G28, `SmallGroup(729, 41)` and `SmallGroup(729, 88)`,
are covered at [G29](#g29--the-last-two-order-729-groups-360-of-360).
The bundle shipped here is the G29 bundle with all 360 records, and the
tables and expected outputs below describe it; its other 358 records are
byte-identical to those of G28.

Fairness of these groups is conditional on G27's unformalized index-p² and class-two-quotient arguments and G26's order-p deletion; SmallGroup ids and the 360-group inventory rest on GAP.

### The G27 certificate file is positional

[order729_certificates.jsonl.gz](order729_certificates.jsonl.gz) keys
each word by its `row:profile` position and writes each letter as a
position in a listing of `H`. Both come from `IsomorphismGroups(model, h)`
in [order729_groups.g](order729_groups.g), whose output depends on GAP's
random state. Observed with GAP 4.16.1 and SmallGrp 1.7.0:

- the documented one-session export followed by the replay stops with a
  `KeyError`; exporting one group per GAP process, the stored file
  replays for 114 of the 153 certified groups;
- changing only the random seed changes the row order and the subgroup
  listings of some groups, while the multiplication table and the set
  of pairs `(H as a set, c)` stay the same.

So the stored words do not replay across GAP sessions. They are not
thereby wrong: only their addressing is unstable. Whether GAP 4.11.1
with SmallGrp 1.4.1 reproduces the stored order is unconfirmed; the
version and the session history are both candidate explanations.
Nothing below uses the positional file except as a source of words,
each of which is replayed on explicit data.

### Portable records

[order729_portable.jsonl.gz](order729_portable.jsonl.gz) has one line
per group: permutation generators on 729 points (the right regular
action, point 0 the identity) and, for every row, the subgroup `H` and
the element `c` as explicit points, the rule used, and for a sweep row
every endpoint set with its word. A letter means: multiply by a listed
endpoint, then by `c` or `c⁻¹`.

| | Groups | Class 3 | Class 4 | Class 5 |
| --- | ---: | ---: | ---: | ---: |
| In the bundle at G28 | 358 | 282 | 69 | 7 |
| Added at G29 | 2 | 0 | 2 | 0 |
| In the bundle now | 360 | 282 | 71 | 7 |

The 360 records hold 14,901 rows (14,786 in the 358 records of G28):

| Rule | Index | Rows | Words |
| --- | ---: | ---: | ---: |
| index-`p²` theorem | 9 | 10,624 | — |
| class-two core quotient | 27, 81 | 649 | — |
| replayed sweeps | 27 | 3,001 | 152,050 |
| replayed sweeps | 81 | 627 | 2,508 |

Sixty-two groups have no sweep row and rest on the two G27 rules alone.

### Where the words come from

The 205 groups beyond G27's 153 split as 67 + 138.

- **Tiered search, 67 groups.** The G27 search stopped at 12,000 nodes
  for each of six seeds per profile. A depth-first search that prefers
  the move with fewest onward cosets and remembers failed states was
  run at 2·10⁵ and then 2·10⁷ nodes per profile. It closed 67 groups
  and left 1,469 profiles without a word in the other 140. The same
  search re-derived the words of the 39 certified groups whose stored
  words do not replay; the other 114 records use the stored words.
- **Periodic words, 138 groups.** A word is periodic if it is
  `u u u …` cut to length `[G:H]−1`. Searching blocks `u` of length 1,
  3, 9 or 27 over small subsets of the endpoint set
  ([order729_periodic_search.py](order729_periodic_search.py)) fills
  1,464 of the 1,469 profiles and closes 138 of the 140 groups: 71 of
  class three, 60 of class four and seven of class five. In these 138
  records 1,423 words are periodic fills:

  | Index | Block length | Words |
  | --- | ---: | ---: |
  | 27 | 3 | 832 |
  | 81 | 1 | 3 |
  | 81 | 3 | 41 |
  | 81 | 9 | 547 |

A periodic word is an ordinary sweep word. Periodicity and the use of
fewer endpoints only narrow the search; the record format and the
checks are those of every other word. The bound in the unitriangular
section still applies: a block repeated to cover `[G:H]` cosets needs a
return product of order at least `[G:H]/|u|`.

### The two groups open at G28

| Group | Class | Lower central orders | Profiles open at G28 |
| --- | ---: | --- | ---: |
| `SmallGroup(729, 41)` | 4 | 729, 81, 27, 3, 1 | 2 |
| `SmallGroup(729, 88)` | 4 | 729, 27, 9, 3, 1 | 3 |

At G28 the gaps of each group lay on a single exported pair `(H, c)`
with `H` cyclic of order nine, hence index 81, and the endpoint set was
`{a, a⁻¹}` for a generator `a` of `H`: two of the three such sets in
group 41, all three in group 88. Every other profile of both groups had
a word. No obstruction was shown and no search exhausted the sweep
tree, so these five profiles were open, not refuted. Words for all five
are recorded at [G29](#g29--the-last-two-order-729-groups-360-of-360).

### What the scripts establish

All three use the Python standard library only and read the bundle
next to them by default.

- [order729_portable_check.py](order729_portable_check.py): the
  generators give a regular group of order 729 of the stated class, at
  least three; each `H` is a nonnormal subgroup of order 9, 27 or 81
  with `⟨H,c⟩=G`; index-nine rows have `|H|=81`; class-two rows have
  `γ₃(G)≤H`; on sweep rows the listed endpoint sets are exactly those
  of all irredundant ordered prefixes of `H`, and each word has length
  `[G:H]−1`, uses listed endpoints only and visits every left coset
  of `H` once.
- [order729_independent_check.py](order729_independent_check.py): a
  second implementation sharing no code with the first. For every
  irredundant ordered generating sequence of `H` it recomputes the
  endpoints of all prefix-saturating block paths and requires a listed
  endpoint set inside them whose word is a lift. Prefix saturation
  fixes the color counts, so these endpoints are displacements of one
  profile and the word is a lift of that profile; one such profile per
  ordering supports a fair inside mixture by the proof of the G10
  prefix criterion.
- [order729_completeness.py](order729_completeness.py): enumerates all
  subgroups of order at most 81, forms every required pair
  `(H,{c,c⁻¹})` and merges pairs under inner automorphisms and
  automorphisms found by search, each verified as a bijective
  homomorphism. Every resulting class contains a row in all 360
  records, so the rows are complete up to automorphisms found: 357
  groups with ten found automorphisms, groups 10, 11 and 321 with
  sixty.

A record with a row deleted passes both replay checkers; only the
completeness script catches it.

None of the scripts establishes:

- the G27 index-`p²` theorem and class-two core quotient rule (62
  groups rest on them alone) or the reduction from sweeps to fairness;
- G26's treatment of deletions to subgroups of order three, and the
  normal deletions;
- that a record's generators define the SmallGroup named by its id;
- that the inventory is all 360 higher-class groups, or that the 360
  recorded groups are pairwise nonisomorphic.

```sh
cd programs/gillibert
python3 -m unittest test_order729_portable
python3 order729_portable_check.py --jobs 4
python3 order729_independent_check.py --jobs 4
python3 order729_completeness.py --jobs 4
python3 order729_periodic_search.py --ids 72,95
```

Expected first lines of the two replay checkers: `360 groups pass, 0
fail; rows/words: {'index9': 10624, 'class_two_quotient': 649, 'sweeps':
3628, 'words': 154558, 'class3': 282, 'class4': 71, 'class5': 7}` and
`360 pass, 0 fail; …`. The completeness script ends with `360 groups
complete, 0 not shown complete`.

## G29 — The last two order-729 groups: 360 of 360

Every exported row is covered by an applicable G27 rule or by replayed
sweeps for all 360 higher-class groups of order 729: 282 of class three,
71 of class four and seven of class five.

Fairness of these groups is conditional on G27's unformalized index-p² and class-two-quotient arguments and G26's order-p deletion; SmallGroup ids and the 360-group inventory rest on GAP.

Sixty-two groups have no sweep row and rest on the two G27 rules alone.
Nothing in the order-729 certificates is formalized in Lean. This is a
replayed certificate with the stated dependencies, not an unconditional
theorem about order 729.

### The five words

G28 left five index-81 profiles without a word, each with endpoint set
`{a, a⁻¹}` for a generator `a` of a cyclic `H` of order nine.

| Group | Profiles | Origin of the word |
| --- | ---: | --- |
| `SmallGroup(729, 88)` | 3 | Depth-first search restarted with random move orders; two of the three endpoint sets share one word |
| `SmallGroup(729, 41)` | 2 | The word already recorded for the third endpoint set of the same pair, with the two endpoint indices swapped |

For group 41 the three endpoint sets are `{a, a⁻¹}`, `{a⁴, a⁻⁴}` and
`{a⁷, a⁻⁷}`, and the maps `a ↦ a⁴`, `a ↦ a⁷` fixing `c` suggested the
transfer. The transfer is not used as an argument: each word is stored
with its own endpoint set and replayed on it like every other word.

No search exhausted a sweep tree at any stage, and no profile was ever
shown to have no word; the G28 gaps were limits of bounded searches.

### Checks

The scripts and commands are those of
[G28](#what-the-scripts-establish), unchanged, and so are their limits.
The 358 records of G28 are byte-identical in the new bundle. On the
two new records the completeness script finds 78 classes for group 41
and 37 for group 88, each containing a row.
