from math import comb, isqrt, prod


def cycle_norms(limit):
    trace = [2, 13]
    for m in range(2, limit + 1):
        trace.append(13 * trace[m-1] - trace[m-2])
    norms = {}
    for m in range(3, limit + 1):
        known = 11 * (15 if m % 2 == 0 else 1)
        known *= prod(norm**2 for d, norm in norms.items() if m % d == 0)
        square, remainder = divmod(trace[m] - 2, known)
        norm = isqrt(square)
        assert remainder == 0 and norm**2 == square and norm > 0
        norms[m] = norm
    return norms


def minimum_pairs(incidences, vertices):
    q, rem = divmod(incidences, vertices)
    return vertices * comb(q, 2) + rem * q


def possible_degree15_counts(use_odd_degrees=False):
    counts = {0}
    for b in range(1, 5180 // 54 + 1):
        a_max = (4995 - 54*b) // 25 if use_odd_degrees else (5180 - 54*b) // 26
        for a in range(1, a_max + 1, 2):
            low = 185 - a - b
            if low <= 0:
                continue
            t_max = b if use_odd_degrees else 2*b
            excess = (3 if use_odd_degrees else 4)*b
            for t in range(0, t_max + 1, 2):
                for u in range(min(excess - 2*t, 8*a) + 1):
                    v = 15*b - t - u
                    if v <= 13*low and (minimum_pairs(t, b) + minimum_pairs(u, a)
                                        + minimum_pairs(v, low) <= comb(b, 2)):
                        counts.add(b)
    return counts


if __name__ == "__main__":
    norms = cycle_norms(185)
    assert (norms[3], norms[4], norms[5]) == (14, 13, 181)
    assert all(isqrt(value)**2 != value for value in norms.values())
    print("N=185: checked 183 nonsquare real cyclotomic norms (conductors 3..185).")
    assert possible_degree15_counts() == set(range(45))
    print("N=185, minimum degree 13: incidence inequalities permit 0..44 degree-15 vertices.")
    assert possible_degree15_counts(use_odd_degrees=True) == set(range(37))
    print("N=185, minimum degree 13: including nontriangle edges improves the cap to 36.")
    parameters = [(lam, mu) for lam in range(52) for mu in range(1, 53)
                  if 132*mu == 52*(51-lam)]
    assert parameters == [(18, 13)]
    assert isqrt(181)**2 != 181 and 52 + 92*(18-13) != 0
    print("N=185, degree 12 regular case: the only connected strongly regular defect parameters fail trace.")
