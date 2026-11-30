"""Check the two finite enumerations and the bounds in S6 (stdlib only)."""

from itertools import combinations, combinations_with_replacement, permutations, product


def degree_shapes():
    partitions = [p for k in range(4, 7)
                  for p in combinations_with_replacement((2, 3, 4), k)
                  if sum(p) == 13]
    for shape in combinations_with_replacement(partitions, 3):
        lows = [2 * p.count(2) for p in shape]
        if all(sum(lows) - low <= 4 * p.count(4) for p, low in zip(shape, lows)):
            yield tuple(tuple(reversed(p)) for p in sorted(shape, key=len))


def respects_degrees(sizes):
    return [p for p in permutations(range(len(sizes)))
            if all(a == sizes[b] for a, b in zip(sizes, p))]


def has_family(shape):
    words = list(product(*(range(len(p)) for p in shape)))
    bits = [1 << i for i in range(len(words))]
    forbidden = [[0] * len(words) for _ in words]
    for i, j, k in combinations(range(len(words)), 3):
        if all(len({a, b, c}) != 2 for a, b, c in zip(words[i], words[j], words[k])):
            forbidden[i][j] |= bits[k]
            forbidden[i][k] |= bits[j]
            forbidden[j][k] |= bits[i]
            forbidden[j][i] |= bits[k]
            forbidden[k][i] |= bits[j]
            forbidden[k][j] |= bits[i]

    p1, p2 = map(respects_degrees, shape[1:])
    options = []
    for a, size in enumerate(shape[0]):
        options.append([])
        for subset in combinations((i for i, w in enumerate(words) if w[0] == a), size):
            mask = sum(bits[i] for i in subset)
            blocks = 0
            for i, j in combinations(subset, 2):
                blocks |= forbidden[i][j]
            if blocks & mask:
                continue
            counts = tuple(tuple(sum(words[i][j] == b for i in subset) for b in range(len(shape[j])))
                           for j in (1, 2))
            if any(x > y for row, sizes in zip(counts, shape[1:]) for x, y in zip(row, sizes)):
                continue
            if a == 0:
                pairs = tuple(words[i][1:] for i in subset)
                if any(tuple(sorted((p[b], q[c]) for b, c in pairs)) < pairs
                       for p, q in product(p1, p2)):
                    continue
            options[-1].append((subset, mask, blocks, counts))

    def extend(a, selected, blocked, room):
        if a == len(options):
            return True
        for subset, mask, blocks, counts in options[a]:
            if blocked & mask or any(blocks & bits[i] for i in selected):
                continue
            left = tuple(tuple(x - y for x, y in zip(row, used)) for row, used in zip(room, counts))
            if any(x < 0 for row in left for x in row):
                continue
            next_blocked = blocked | blocks
            for i, j in product(selected, subset):
                next_blocked |= forbidden[i][j]
            if extend(a + 1, selected + subset, next_blocked, left):
                return True
        return False

    return extend(0, (), 0, shape[1:])


def hexagon_upper():
    cones = list(permutations(range(3), 2))
    vertices = [v for v in product((0, 1), repeat=3) if sum(v) in (1, 2)]
    opposite_cones = [(i, cones.index((b, a))) for i, (a, b) in enumerate(cones) if a < b]
    opposite_vertices = [(i, vertices.index(tuple(1 - a for a in v)))
                         for i, v in enumerate(vertices) if sum(v) == 1]
    no_agreement = [(i, j) for i, (a, b) in enumerate(cones)
                    for j, (c, d) in enumerate(cones[:i]) if a != c and b != d and (a, b) != (d, c)]
    endpoints = [[j for j, v in enumerate(vertices) if v[a] == 0 and v[b] == 1]
                 for a, b in cones]
    best = 0
    for interior in product(range(5), repeat=6):
        if sum(interior) + 6 <= best:
            continue
        if any(interior[i] and interior[j] and max(interior[i], interior[j]) > 2
               for i, j in no_agreement):
            continue
        caps = [2] * 6
        for i, size in enumerate(interior):
            if size:
                for j in endpoints[cones.index(cones[i][::-1])]:
                    caps[j] = min(caps[j], int(size <= 2))
        for counts in product(*(range(cap + 1) for cap in caps)):
            if any(counts[i] + counts[j] > 2 for i, j in opposite_vertices):
                continue
            sizes = [size + sum(counts[j] for j in ends) for size, ends in zip(interior, endpoints)]
            if max(sizes) > 4:
                continue
            if any(min(sizes[i], sizes[j]) >= 2 and max(sizes[i], sizes[j]) >= 3
                   for i, j in opposite_cones):
                continue
            best = max(best, sum(interior) + sum(counts))
    return best


if __name__ == "__main__":
    shapes = list(degree_shapes())
    assert len(shapes) == 6
    for shape in shapes:
        assert not has_family(shape), shape
    print(f"Length 3: size 13 excluded for all {len(shapes)} degree profiles")

    cap = hexagon_upper()
    assert cap == 12, cap
    print(f"Two disjoint projection anchors: hexagon bound {cap}")

    singles = (40, 47, 51, 55, 59, 63)
    medium = (10, 7, 6, 6, 6, 0)
    heavy = (4, 4, 1, 0, 0, 0)
    intersecting = max(1 + s + 20 + 2 * m + 2 * h for s, m, h in zip(singles, medium, heavy))
    closed = 1 + (5 * (48 - 1) + 2 * (5 * 15) + 10 * 6) // 3
    assert (intersecting, closed, intersecting + closed) == (92, 149, 241)
    print(f"Length 5: arbitrary-alphabet bound {closed} + {intersecting} = {closed + intersecting}")
