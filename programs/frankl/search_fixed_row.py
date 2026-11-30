"""Enumerate fully supported separating families with no members of size 1 or 2."""

from itertools import combinations


def members(n):
    top = (1 << n) - 1
    if top.bit_count() < 3:
        return
    optional = [s for s in range(top) if s == 0 or s.bit_count() >= 3]
    for size in range(len(optional) + 1):
        for subset in combinations(optional, size):
            # Full support forces the top row by union closure.
            family = (*subset, top)
            lookup = set(family)
            if all(x | y in lookup for x, y in combinations(family, 2)):
                yield family


def fibers(family, n):
    return [tuple(x for x in family if x & (1 << i)) for i in range(n)]


def fixed_row_exists(family, upper_fibers):
    for upper in upper_fibers:
        lower = set(family).difference(upper)
        for row in upper:
            if len({x | row for x in lower}) == len(lower):
                return True
    return False


def census(n):
    separating = blocked = residual_blocked = 0
    first = None
    for family in members(n):
        upper = fibers(family, n)
        if len(set(upper)) != n:
            continue
        separating += 1
        if not fixed_row_exists(family, upper):
            blocked += 1
            if len(family) > 2 * n and any(x.bit_count() == 3 for x in family):
                residual_blocked += 1
                if first is None:
                    first = family
    return separating, blocked, residual_blocked, first


def main():
    expected = [(0, 0, 0), (0, 0, 0), (0, 0, 0), (10, 0, 0), (8498, 156, 156)]
    witness = (7, 11, 15, 21, 23, 26, 27, 28, 29, 30, 31)
    print("n  separating  fixed-row failures  failures with |F|>2n and a triple")
    for n, counts in enumerate(expected, start=1):
        separating, blocked, residual, first = census(n)
        assert (separating, blocked, residual) == counts
        assert first == (witness if n == 5 else None)
        print(f"{n}  {separating:10}  {blocked:18}  {residual:31}")

    upper = fibers(witness, 5)
    assert [len(fiber) for fiber in upper] == [8] * 5
    matching = {26: 27, 28: 29, 30: 31}
    assert set(matching) == set(witness).difference(upper[0])
    assert len(set(matching.values())) == len(matching)
    assert all(y in upper[0] and x | y == y for x, y in matching.items())
    print("first residual witness (bitmasks):", witness)
    print("frequency counts:", tuple(map(len, upper)))
    print("inclusion matching for point 0:", matching)


if __name__ == "__main__":
    main()
