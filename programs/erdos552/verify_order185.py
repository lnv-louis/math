from math import isqrt, prod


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


if __name__ == "__main__":
    norms = cycle_norms(185)
    assert (norms[3], norms[4], norms[5]) == (14, 13, 181)
    assert all(isqrt(value)**2 != value for value in norms.values())
    print("N=185: checked 183 nonsquare real cyclotomic norms (conductors 3..185).")
