"""Exhaust the labeled union-closed families on up to five coordinates."""

from collections import Counter
from fractions import Fraction

from search_matching import union_closed_families


def block_cube(family, coordinate_masks):
    blocks = {}
    for i, mask in enumerate(coordinate_masks):
        profile = family & mask
        if profile:
            blocks[profile] = blocks.get(profile, 0) | (1 << i)
    cube = {0}
    for block in blocks.values():
        cube |= {row | block for row in cube}
    return sum(1 << row for row in cube) == family


def census(width):
    rows = range(1 << width)
    coordinate_masks = [
        sum(1 << row for row in rows if row & (1 << i)) for i in range(width)
    ]
    total = 0
    half = Counter()
    minimum_by_size = {}
    strict_minimum = None
    for family in union_closed_families(width):
        if not family:
            continue
        total += 1
        size = len(family)
        mask = sum(1 << row for row in family)
        peak = max((mask & coordinate).bit_count() for coordinate in coordinate_masks)
        if 2 * peak <= size:
            assert block_cube(mask, coordinate_masks), family
            half[size] += 1
        if peak:
            assert 2 * peak >= size, family
            minimum_by_size[size] = min(peak, minimum_by_size.get(size, peak))
        if 2 * peak > size and (
            strict_minimum is None or peak * strict_minimum[1] < size * strict_minimum[0]
        ):
            strict_minimum = (peak, size)
    return total, dict(sorted(half.items())), minimum_by_size, Fraction(*strict_minimum)


def main():
    print("width  nonempty families  at-or-below-half counts by size  least peak above half")
    for width, expected_total in enumerate((3, 13, 121, 4959, 2771103), start=1):
        total, half, minimum_by_size, strict_minimum = census(width)
        assert total == expected_total
        assert strict_minimum == Fraction(1 << (width - 1), (1 << width) - 1)
        print(width, total, half, strict_minimum)
    print("width five minimum peak counts by size:")
    minima = tuple(minimum_by_size[size] for size in range(1, 33))
    assert minima == (
        1, 1, 2, 2, 3, 4, 4, 4, 5, 6, 7, 7, 8, 8, 8, 8,
        9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 16, 16, 16,
    )
    print(minima)


if __name__ == "__main__":
    main()
