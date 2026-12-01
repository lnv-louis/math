"""Exhaust nonworsening closed subfamilies of small truncated cubes (F8)."""

from fractions import Fraction

from search_matching import union_closed_families


def peak(family, width):
    return max(sum(bool(row & (1 << i)) for row in family) for i in range(width))


def census(width):
    cube = {row for row in range(1 << width) if row == 0 or row.bit_count() >= 3}
    size = len(cube)
    count = (1 << (width - 1)) - width
    assert peak(cube, width) == count
    best = None
    witnesses = 0
    example = None
    total = 0
    for remaining in union_closed_families(width):
        if not remaining or len(remaining) == size or not cube.issuperset(remaining):
            continue
        if remaining[-1] == 0:
            continue
        total += 1
        if peak(remaining, width) * size > count * len(remaining):
            continue
        removed = cube.difference(remaining)
        deleted = len(removed)
        rank_sum = sum(row.bit_count() for row in removed)
        assert rank_sum * size >= deleted * width * count
        largest = max(row.bit_count() for row in removed)
        assert deleted >= (1 << (largest - 1)) - largest
        edges = sum(
            (row ^ (1 << i)) in removed
            for row in removed
            for i in range(width)
            if row & (1 << i)
        )
        triples = sum(row.bit_count() == 3 for row in removed)
        assert rank_sum <= edges + deleted + 2 * triples
        assert (1 << (2 * edges)) <= deleted ** deleted
        if best is None or deleted < best:
            best, witnesses, example = deleted, 0, remaining
        if deleted == best:
            witnesses += 1
    return total, Fraction(count, size), best, witnesses, example


def main():
    print("width  proper closed subfamilies with support  original peak  "
          "min deletion  optima  example retained (row masks)")
    results = [census(width) for width in range(3, 6)]
    assert [result[:4] for result in results] == [
        (1, Fraction(1, 2), None, 0),
        (39, Fraction(2, 3), 3, 4),
        (10069, Fraction(11, 17), 12, 15),
    ]
    for width, result in enumerate(results, start=3):
        print(width, *result)


if __name__ == "__main__":
    main()
