"""Construct and exhaustively check the S4 word families without SAT."""
from collections import defaultdict
from itertools import product


def s4_family(r):
    if r < 3:
        raise ValueError("the construction needs at least three petals")
    k = r - 1
    base = set(product(range(k - 1), range(k), range(k)))
    x_rows = {(k - 1, b, k + (b - 1) * k + j)
              for b in range(1, k) for j in range(k)}
    x_column = {(k - 1, b, k - 1) for b in (0, *range(k, 2 * k - 1))}
    y = {(k, 0, c) for c in range(k - 1)}
    return base | x_rows | x_column | y


def has_sunflower(family, r):
    def has_matching(edges, need):
        if need == 0:
            return True
        # Each remaining coordinate needs at least 'need' unused letters.
        if len(edges) < need or any(len(set(c)) < need for c in zip(*edges)):
            return False
        for i, edge in enumerate(edges):
            compatible = [other for other in edges[i + 1:]
                          if all(x != y for x, y in zip(edge, other))]
            if has_matching(compatible, need - 1):
                return True
        return False

    # Partition by the common letters on constant coordinates, then find
    # r words with disjoint letters in each of the other coordinates.
    for constant in product((False, True), repeat=3):
        if all(constant):
            continue
        groups = defaultdict(list)
        for word in sorted(family):
            key = tuple(x for x, fixed in zip(word, constant) if fixed)
            edge = tuple(x for x, fixed in zip(word, constant) if not fixed)
            groups[key].append(edge)
        if any(has_matching(edges, r) for edges in groups.values()):
            return True
    return False


if __name__ == "__main__":
    for r in range(3, 7):
        assert has_sunflower({(0, 0, i) for i in range(r)}, r)
        family = s4_family(r)
        assert len(family) == (r - 1) ** 3 + r - 2
        assert not has_sunflower(family, r)
        print(f"r={r}: {len(family)} words, no {r}-petal pattern")
