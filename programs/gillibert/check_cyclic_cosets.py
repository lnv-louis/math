"""Finite checks for cyclic coset blocks and their prefix rank bounds."""

from itertools import combinations, permutations
from math import gcd


def generated(one, mul, generators):
    seen = {one}
    pending = [one]
    while pending:
        x = pending.pop()
        for s in generators:
            y = mul(x, s)
            if y not in seen:
                seen.add(y)
                pending.append(y)
    return frozenset(seen)


def block_path(one, mul, order):
    path = [one]
    for s in order:
        stride = mul(path[-1], s)
        base = one
        seen = set()
        expanded = []
        while base not in seen:
            row = [mul(base, x) for x in path]
            assert seen.isdisjoint(row)
            seen.update(row)
            expanded.extend(row)
            base = mul(base, stride)
        path = expanded
    return path


def check_order(one, mul, order):
    path = block_path(one, mul, order)
    assert len(set(path)) == len(path) and path[0] == one
    assert set(path) == generated(one, mul, order)
    counts = dict.fromkeys(order, 0)
    for x, y in zip(path, path[1:]):
        label, = (s for s in order if mul(x, s) == y)
        counts[label] += 1
    prefix_count = 0
    for i, s in enumerate(order, 1):
        prefix_count += counts[s]
        h = len(generated(one, mul, order[:i]))
        assert prefix_count == len(path) - len(path) // h
    return path


def circulant_orders(n):
    """Test every ordering of every connected set of undirected colors."""
    colors = range(1, n // 2 + 1)
    checked = 0
    for k in colors:
        for subset in combinations(colors, k):
            if gcd(n, *subset) == 1:
                for order in permutations(subset):
                    # Positive representatives suffice to build the path.
                    check_order(0, lambda x, y: (x + y) % n, order)
                    checked += 1
    return checked


def compositions(total, k):
    if k == 1:
        yield (total,)
    else:
        for v in range(total + 1):
            for tail in compositions(total - v, k - 1):
                yield (v, *tail)


def circulant_profiles(n):
    """Compare all attained profiles and all integral rank-feasible vectors."""
    k = n // 2
    ranks = [
        (ix, n - gcd(n, *(i + 1 for i in ix)))
        for size in range(1, k + 1)
        for ix in combinations(range(k), size)
    ]
    attained = set()
    for rest in permutations(range(1, n)):
        count = [0] * k
        for a, b in zip((0, *rest), rest):
            d = abs(a - b)
            count[min(d, n - d) - 1] += 1
        attained.add(tuple(count))
    feasible = {
        v for v in compositions(n - 1, k)
        if all(sum(v[i] for i in ix) <= rank for ix, rank in ranks)
    }
    assert attained <= feasible
    return len(attained), feasible - attained


def modular_mul(x, y):
    a, b = x
    c, d = y
    return (a + 4**b * c) % 9, (b + d) % 3


def modular_groups_check():
    """Enumerate all subgroups of C9 ⋊ C3 and test each cyclic factor product."""
    one = (0, 0)
    mul = modular_mul
    elements = {(a, b) for a in range(9) for b in range(3)}
    subgroups = {frozenset({one})}
    pending = list(subgroups)
    for h in pending:
        for a in elements - h:
            k = generated(one, mul, (*h, a))
            if k not in subgroups:
                subgroups.add(k)
                pending.append(k)
    for h in subgroups:
        for a in elements:
            cyclic = generated(one, mul, (a,))
            assert {mul(x, y) for x in cyclic for y in h} == {
                mul(x, y) for x in h for y in cyclic
            }
    labels = ((1, 0), (0, 1), (8, 0), (0, 2))
    for order in permutations(labels):
        assert len(check_order(one, mul, order)) == len(elements)
    return len(subgroups)


if __name__ == "__main__":
    for n in range(2, 11):
        attained, holes = circulant_profiles(n)
        print(f"n={n}: {circulant_orders(n)} color orders, "
              f"{attained} profiles, {len(holes)} integral holes")
    print(f"Order 27: {modular_groups_check()} subgroups, 24 label orders")
