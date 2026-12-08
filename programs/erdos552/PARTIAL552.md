# Erdős #552(ii): two partial results

**Status: (ii) is open.** This page proves no case of (ii). It records
two partial results. Each one restricts a class of graphs at the orders
that (ii) concerns. Work by lnv-louis
(lane reports, independent referee passes and an independent recount).
2026-12-04.

## 1. The problem

[Erdős #552](https://www.erdosproblems.com/552) (Burr, Erdős, Faudree,
Rousseau and Schelp, 1989) asks for $R(C_4,S_n)$, where $S_n=K_{1,n}$.
Its second question, called (ii) here, is:

> In particular, is it true that, for any $c>0$, there are infinitely
> many $n$ such that $R(C_4,S_n)\le n+\sqrt n-c$?

The page says: "Erdős offered \$100 for a proof or disproof of the
second question in [BEFRS89]."

The known bounds are $n+\sqrt n-6n^{11/40}\le R(C_4,S_n)\le n+\lceil\sqrt n\rceil+1$
(BEFRS89 and Parsons 1975). In every known case
$R(C_4,S_n)=n+\lceil\sqrt n\rceil+\{0,1\}$. Zhang, Chen and Cheng
asked whether this holds for all $n\ge2$. If it does, the answer
to (ii) is no.

## 2. Reformulation

Let $\mu(N)$ be the largest minimum degree of a $C_4$-free graph on
$N$ vertices. Erdős himself often used this minimum-degree form
(see [#85](https://www.erdosproblems.com/85) and the #552 page). Call
$N$ a **deficit-two order** if $\mu(N)\le\lfloor\sqrt N\rfloor-2$.

**Lemma 0.** There are infinitely many deficit-two orders if and only if
there are infinitely many $n$ with $R(C_4,S_n)\le n+\sqrt n-\tfrac12$.
This is (ii) at $c=\tfrac12$, and it implies (ii) for every
$0<c\le\tfrac12$.

*Proof idea.* Take a graph $G$ on $N$ vertices. Its complement contains
$S_n$ if and only if $G$ has a vertex of degree at most $N-1-n$. Put
$n=N+1-\lfloor\sqrt N\rfloor$ and compare with
$\lfloor\sqrt n\rfloor$. Lean:
`infinitely_many_deficit_two_iff_half_saving` in `HalfSaving.lean`.
There, `RamseyBound n N` states that every $C_4$-free graph on `Fin N`
has a complement containing `completeBipartiteGraph Unit (Fin n)`.

## 3. The progression

Put $q=740+1764j$ ($j\ge0$) and $N=q^2+q+2$. Then $\lfloor\sqrt N\rfloor=q$,
so "degree at most $q-2$" means deficit two. We have $q\equiv0\pmod 4$,
$q+1\equiv3\pmod9$ and $q+2\equiv7\pmod{49}$. By Bruck–Ryser, no
projective plane has order $q+1$ or $q+2$. This fact gives the reason
to study these orders. The proofs of R2 and R3 do not use it.

$N/2=F(j)=1555848j^2+1306242j+274171$. This polynomial is primitive and
irreducible. Its discriminant is $-7\cdot882^2$, and it has no fixed
prime divisor ($\rho_F(2)=\rho_F(3)=\rho_F(7)=0$; elsewhere
$\rho_F(p)=1+\chi_{-7}(p)$).

## 4. Results

**Theorem R2 (solvable transitive groups).** The progression contains
$\gg X/\log X$ values $q\le X$ with this property: every $C_4$-free graph
on $N=q^2+q+2$ vertices that admits a solvable transitive group of
automorphisms has degree at most $q-2$. This covers every $C_4$-free
Cayley graph at these orders, because these $N$ are squarefree and every
group of squarefree order is solvable. The Cayley case also has a
separate direct proof (`cayley_forcing.md`). R2 does not use CFSG.

**Theorem R3 (all vertex-transitive graphs; conditional).** Assume CFSG
and the classifications in the box below, including the Yu–Zhou
preprint. Then there are $\gg X/\log X$ values $q\le X$ on the
progression with this property: every vertex-transitive $C_4$-free graph
on $N=q^2+q+2$ vertices has degree at most $q-2$.

R2 and R3 are restricted to these classes. They do not give a
deficit-two order: an order with a $C_4$-free graph outside the class
of minimum degree $q-1$ is not excluded.

> **Carried hypotheses** (results that are cited, not proved here)
>
> - **Lemke Oliver (2012), Theorem 1.** An irreducible quadratic $G$ with
>   positive leading coefficient and $\Gamma_G\ne0$ takes values in $P_2$
>   (squarefree, at most two prime factors) infinitely often. R2 and R3
>   need the count $\gg x/\log x$. Theorem 1 states only infinitude. The
>   count comes from the proof (§§2.1 and 2.3) and from the remark in
>   §2.1 that states $\#(\mathcal A\cap P_2)\gg x/\log x$. The paper is
>   published and refereed. Used in R2 and R3.
> - **Burnside's prime-degree theorem.** A transitive group of prime
>   degree is doubly transitive or affine. This is classical and does
>   not use CFSG (see Müller's short proof). Used in R2 and R3.
> - **CFSG.** Used only in R3, through the three items below.
> - **McKay–Praeger, Theorem 1.** This lists the orders $rp$ at which a
>   vertex-transitive graph can fail to be Cayley. Its primitive cases
>   use CFSG. Used in R3 for the halves case and the involution
>   quotient.
> - **Du–Tian–Yu, §3, Tables 1–2 and Lemmas 3.12–3.14.** These give the
>   primitive groups of rank $\ge3$ and degree $2rs$, from the
>   Gamble–Praeger lists, which use CFSG. Used in R3. Checked in the
>   published PDF for this page: the infinite families have triangular
>   degree. Lemmas 3.12 (both cases), 3.13 and 3.14 state two nontrivial
>   suborbits for the Grassmann and orthogonal rows. Every other row
>   has a fixed degree $\le2162$.
> - **Yu–Zhou, arXiv:2610.35976v1: Theorem 1.1, Table 1, Lemma 3.2(5)(a)
>   and Proposition 2.11.** These classify the quasiprimitive
>   imprimitive groups of degree $2pq$ with $p>q>5$, and they use CFSG.
>   Their $q$ is our $r$. **This is a preprint and has not been
>   refereed.** R3 uses the action list only. It does not use the
>   Hamiltonicity theorem. The statements were checked against the v1
>   PDF. The proofs were not checked.
> - **Gamble–Praeger (non-Cayley orders $2rp$).** This is used only as an
>   optional shortcut in the finite tally. The asymptotic proof of R3
>   does not use it. Without it the tally is the same.

## 5. Proof sketches

Full proofs are in `programs/erdos552/`. The file is given for each step.

**Two-fibre packing** (`symmetric_forcing.md`). Suppose a semiregular
abelian group has $b$ orbits on a $C_4$-free graph with minimum degree
$\ge q-1$. Then the degree inside an orbit is at most 2, and
$(q-3)^2/(b-1)-(q-3)\le N/b-1$. This fails when $(b+3)^2\le q+10$, in
particular for $b=2$. The same bound holds for a semiregular cyclic group
of prime order $p>q+3$. In a vertex-transitive graph, such an element
exists by Cauchy's theorem. It cannot fix a vertex, since its degree is
at most $q+1<p$.

**R2, Cayley case** (`cayley_forcing.md`). Lemke Oliver gives
$\gg X/\log X$ indices with $N/2\in P_2$. If $N/2$ is prime, or if
$N/2=rp$ with $r\nmid p-1$, then the index-two sign kernel of the regular
group is abelian. Two-fibre packing then applies. If $r\mid p-1$ and
$(2r+3)^2\le q+10$, a semiregular $C_p$ with $2r$ fibres applies. The
remaining resonant terms number $o(X/\log X)$. For $r\le\eta X$, count
roots modulo $r^2$. For $r>\eta X$, use the fixed-norm Pell equations
$(4tr+2)^2-2t(2q+1)^2=14t+4$.

**R2, solvable case** (`vt_prime_blocks.md`). Normal subgroups with
prime orbits act faithfully on each orbit. A $K_{p,p}$ would otherwise
appear. Burnside then gives an affine or a doubly transitive action. A
normal $C_u$ whose orbits are blocks, together with a semiregular Sylow
element on the quotient of degree $2t$, lifts to a semiregular abelian
group of order $N/2$. Two-fibre packing then applies. In a solvable
group, a minimal normal subgroup has prime order. If that prime is 2,
the induced group on the blocks supplies the odd prime.

**R3** (`vt_nonsolvable.md`). The cases are as follows.

- Primitive, rank 2: the graph is complete.
- Primitive, rank 3: the graph is strongly regular with $\mu=1$, so
  $N=k^2-k\lambda+1$. This is impossible here.
- Primitive, rank $\ge3$, other groups: by the Du–Tian–Yu tables the
  degree is triangular or fixed. Triangular degree gives the fixed-norm
  equation $(2a+1)^2-2(2q+1)^2=15$, so only $O(\log X)$ terms.
- Imprimitive quasiprimitive: by the Yu–Zhou rows, the order is
  resonant, or a cross edge forces degree $>q+1$.
- Not quasiprimitive: an intransitive minimal normal subgroup has
  orbits of size $rp$, $2$, an odd prime $u$, or $2s$. Each case gives
  one of the following:
  - two-fibre packing;
  - a parity contradiction for an odd abelian two-sheeted cover;
  - the doubly transitive bound $u=d(d-1)+1$;
  - a Frattini lift to a semiregular $C_{rp}$.

All the exceptional parameter sets have size $o(X/\log X)$.

## 6. Finite check, $0\le j<3000$ ($q\le5{,}290{,}976$)

`check552.py` is a separate script with exact integer arithmetic. It
does not import or run any lane code. Its author read the lane checker
(`verify_symmetric_forcing.py`, lines 168–287) before writing it, so it
is not a blind recount. It recounts the parameters at which
the stated *sufficient* criteria exclude degree $\ge q-1$. These are
counts of sufficient conditions. They do not say that graphs exist at the
other parameters.

| Criterion | Count |
|---|---:|
| $P^+(N)>q+3$ | 2,287 |
| Exact large-prime packing | 1,107 |
| Cayley conjugation test (beyond packing) | 1,975 (890) |
| $N/2$ prime / nonresonant semiprime | 508 / 1,095 |
| Resonant semiprimes covered by small quotient / left | 18 / 0 |
| **Cayley exclusions** | **2,101** |
| **Solvable transitive exclusions** | **1,671** |
| **All vertex-transitive exclusions** (1,107 + 153 + 409) | **1,669** |

The Cayley count is larger than the solvable count because the
conjugation test uses the regular group, so it applies to Cayley graphs
only. The vertex-transitive exclusions are a subset of the solvable
ones. Without the Gamble–Praeger shortcut the vertex-transitive count is
still 1,669. The smallest resonant index is $j=95$
($N/2=43\cdot329439427$).

## 7. What Lean covers

Lean covers only the finite and algebraic steps.

- `HalfSaving.lean` (Lean 4.33.1, Mathlib `0df444a`) states and proves
  Lemma 0. It also proves the conditional implication from two-order plane
  forcing on the progression to (ii) at $c=\tfrac12$, with Bruck–Ryser
  and the forcing statement as explicit hypotheses. The file was rebuilt
  for this page on that pin (2026-12-04). Every theorem uses only the axioms `propext`,
  `Classical.choice` and `Quot.sound`. There is no `sorry`.
- `CayleyForcing.lean` was written by the referee on Lean 4.19.0 and
  ported here to the same pin as `HalfSaving.lean` (`native_decide`
  replaced by `decide +kernel`). It was rebuilt on 2026-12-04 with the
  same three axioms. It proves the progression residues, the
  discriminant and Pell identities, the packing inequalities, the Cayley
  outside-fibre injection, the quotient-codegree bound, the odd-cover
  parity sum, and the rank-three and two-point-block arithmetic.

Lean does not cover the sieve, the Pell counts, the group-theory
reductions, the cited classifications, or any asymptotic statement.

## 8. What remains open

- (ii) itself, at every $c>0$. No deficit-two order is known.
- Whether a $C_4$-free graph with minimum degree $q-1$ on
  $q^2+q+1+s$ vertices ($s=1,2$) forces a plane of order $q+1$ or $q+2$.
  On the progression this would give (ii) at $c=\tfrac12$.
- R3 without the Yu–Zhou preprint.

## 9. Prior work and novelty

This draft builds on Parsons (exact values at prime-power squares), on
BEFRS89, on Zhang–Chen–Cheng, on Boza (exact values for $n\le38$), and on
He–Ma–Yang (polarity stability at $q^2+q+1$ vertices, for edge counts
near the extremal number).

A literature check was made on 2026-12-04, limited to erdosproblems.com
and arXiv. The #552 page was last edited on 01 Feb 2026. Its forum
thread has one comment (27 Oct 2025), which concerns the Parsons and
Wu et al. equalities. The arXiv searches covered: $C_4$ versus star
Ramsey numbers, $C_4$-free graphs together with vertex-transitive or
Cayley graphs, polarity-graph stability, subplanes with $C_4$-free
graphs or incidences, and Bruck–Ryser with $C_4$.

No prior statement of R2 or R3 was found in these sources. This is
a negative search result, not a priority claim. The minimum-degree
reformulation is classical. Only its formal $c=\tfrac12$ form is
recorded here.

## References

- T. F. Bloom, Erdős Problem #552, https://www.erdosproblems.com/552 (accessed 2026-12-04); and #85, https://www.erdosproblems.com/85.
- S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau, R. H. Schelp, Some complete bipartite graph–tree Ramsey numbers, in *Graph theory in memory of G. A. Dirac* (Sandbjerg, 1985), 1989, 79–89. MR 975993.
- P. Erdős, Some of my favourite problems on cycles and colourings, *Tatra Mt. Math. Publ.* (1996) 7–9. MR 1402943.
- T. D. Parsons, Ramsey graphs and block designs. I, *Trans. Amer. Math. Soc.* 209 (1975) 33–44, doi:10.1090/S0002-9947-1975-0396317-X. MR 396317.
- X. Zhang, Y. Chen, T. C. E. Cheng, Some values of Ramsey numbers for $C_4$ versus stars, *Finite Fields Appl.* 45 (2017) 73–85, doi:10.1016/j.ffa.2016.11.012; Polarity graphs and Ramsey numbers for $C_4$ versus stars, *Discrete Math.* 340 (2017) 655–660, doi:10.1016/j.disc.2016.12.005.
- Y. Wu, Y. Sun, R. Zhang, S. P. Radziszowski, Ramsey numbers of $C_4$ versus wheels and stars, *Graphs Combin.* (2015) 2437–2446. MR 3417246.
- R. J. Lemke Oliver, Almost-primes represented by quadratic polynomials, *Acta Arith.* 151 (2012) 241–261, doi:10.4064/aa151-3-2.
- H. Iwaniec, Almost-primes represented by quadratic polynomials, *Invent. Math.* (1978), doi:10.1007/BF01578070 (background; metadata not checked here).
- P. Müller, Permutation groups of prime degree, a quick proof of Burnside's theorem, arXiv:math/0310200; *Arch. Math.*, doi:10.1007/s00013-005-1421-z (journal metadata not checked here).
- B. D. McKay, C. E. Praeger, Vertex-transitive graphs which are not Cayley graphs, II, *J. Graph Theory* (metadata not checked here).
- A. Gamble, C. E. Praeger, *J. Group Theory*, doi:10.1515/jgth.2000.020 (classification of the vertex-primitive groups of degree $2rp$; title and volume not checked here, publisher page blocked).
- S. Du, Y. Tian, H. Yu, Hamilton cycles in primitive graphs of order 2rs, *Ars Math. Contemp.* 23 (2023) #P3.05, doi:10.26493/1855-3974.2930.8e4.
- H. Yu, T. Zhou, On Hamilton cycles in quasiprimitive graphs of order 2pq, arXiv:2610.35976v1 (26 Oct 2026), preprint.
- R. H. Bruck, H. J. Ryser, *Canad. J. Math.* (1949), doi:10.4153/cjm-1949-009-2 (title and pages not checked here).
- L. Boza, Exact values and bounds for Ramsey numbers of $C_4$ versus a star graph, arXiv:2409.12770.
- J. He, J. Ma, T. Yang, Some exact results on 4-cycles: stability and supersaturation, arXiv:1912.00986.
