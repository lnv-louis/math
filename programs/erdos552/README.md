# Erdős #552(ii): C4 versus stars

Is it true that for every c > 0 there are infinitely many n with
R(C4, K_{1,n}) ≤ n + √n − c? Erdős offered $100 for this second question.
It is **open**. This folder proves no case of it.

[Problem page](https://www.erdosproblems.com/552)

| File | Purpose |
| --- | --- |
| [paper/e552.pdf](paper/e552.pdf) | Readable 4-page paper (LaTeX source alongside) |
| [PARTIAL552.md](PARTIAL552.md) | Front page: the reformulation, Theorems R2 and R3, carried hypotheses, finite check, references |
| [symmetric_forcing.md](symmetric_forcing.md) | Two-fibre packing for semiregular abelian groups and large primes |
| [cayley_forcing.md](cayley_forcing.md) | Cayley graphs on N = q²+q+2, q = 740+1764j: degree ≤ q−2 at ≫ X/log X values |
| [vt_prime_blocks.md](vt_prime_blocks.md) | Solvable transitive groups (R2), without CFSG |
| [vt_nonsolvable.md](vt_nonsolvable.md) | All vertex-transitive graphs (R3), conditional on CFSG and the Yu–Zhou preprint |
| [values/STAR_VALUES.md](values/STAR_VALUES.md) | f(83) = 93, f(102) = 113, f(51) = 59 for f(n) = R(C4, K_{1,n}), with witnesses and [checker](values/check_values.py) |
| [values/ODD_M.md](values/ODD_M.md) | f(m²+2) ≤ m²+m+3 for odd m ≥ 5, except m = 11 and m + 1 a square; exact f(q²−2q+3) = q²−q+3 for q = 2^r, r odd ≥ 3; [checker](values/check_odd_m.py) |
| [check552.py](check552.py) | Independent recount for j < 3000, exact integers (`python3 -B check552.py`, under 1 s) |
| [verify_symmetric_forcing.py](verify_symmetric_forcing.py) | Original checker for the same counts (`python3 -B verify_symmetric_forcing.py`, about 8 s) |
| [lean/HalfSaving.lean](lean/HalfSaving.lean) | Lean: infinitely many deficit-two orders ⇔ (ii) at c = ½ (Lean 4.33.1, Mathlib `0df444a`) |

Both Lean files build with `lake env lean <file>` in any project on Lean 4.33.1 and Mathlib `0df444a`. Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
| [lean/CayleyForcing.lean](lean/CayleyForcing.lean) | Lean: finite and arithmetic steps of R2 and R3 (same pin) |
| [palomar/](palomar/README.md) | Lean package for the Palomar registry: R(C4, K_{1,102}) = 113 and f(m²+2) ≤ m²+m+3 for even m ≥ 4 (Lean v4.35.0-rc2) |

Status of the proofs: each theorem was checked line by line by a referee
who did not write it. The counts for j < 3000 were recomputed by a second,
separate program (2,101 / 1,671 / 1,669 exclusions). Lean covers only the
finite steps. The sieve, the group theory and the cited classifications
are paper proofs.
