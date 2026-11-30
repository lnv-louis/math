"""Search for obstructions to Frankl's inclusion-matching attack (F2)."""

from random import Random


def union_closed_families(n):
    rows = []

    def visit(x, chosen):
        if x < 0:
            yield tuple(reversed(rows))
            return
        yield from visit(x - 1, chosen)
        # Each x | y is above x, so its membership was already decided.
        if all(chosen & (1 << (x | y)) for y in rows):
            rows.append(x)
            yield from visit(x - 1, chosen | (1 << x))
            rows.pop()

    yield from visit((1 << n) - 1, 0)


def union_closure(generators):
    rows = set()
    for x in generators:
        rows |= {x} | {x | y for y in rows}
    return tuple(sorted(rows))


def random_families(n, samples, seed):
    rng = Random(seed)
    for _ in range(samples):
        size = rng.randint(1, 4 * n)
        density = rng.choice((0.25, 0.5, 0.75, 0.9))
        yield union_closure(
            sum(1 << i for i in range(n) if rng.random() < density)
            for _ in range(size)
        )


def inclusion_graph(family, i):
    bit = 1 << i
    upper = [x for x in family if x & bit]
    return {x: [y for y in upper if x | y == y] for x in family if not x & bit}


def maximum_matching(graph):
    """Return a map from matched right vertices to matched left vertices."""
    matching = {}

    def augment(x, seen):
        for y in graph[x]:
            if y in seen:
                continue
            seen.add(y)
            if y not in matching or augment(matching[y], seen):
                matching[y] = x
                return True
        return False

    for x in graph:
        augment(x, set())
    return matching


def hall_witness(graph, matching):
    """Return a deficient left subset and its neighborhood, or None."""
    left = set(graph).difference(matching.values())
    if not left:
        return None
    right = set()
    pending = list(left)
    while pending:
        x = pending.pop()
        for y in graph[x]:
            if y not in right:
                right.add(y)
                if y in matching and matching[y] not in left:
                    left.add(matching[y])
                    pending.append(matching[y])
    return tuple(sorted(left)), tuple(sorted(right))


def supported_frequencies(family, n):
    return sorted(
        ((count, i) for i in range(n) if (count := sum(bool(x & (1 << i)) for x in family))),
        reverse=True,
    )


def family_slack(family, frequencies):
    best = -len(family)
    for count, i in frequencies:
        graph = inclusion_graph(family, i)
        slack = len(maximum_matching(graph)) - len(graph)
        best = max(best, slack)
        if slack == 0:
            # Higher-frequency elements were tried first.
            return 0, count == frequencies[0][0]
    return best, False


def census(label, families, n):
    checked = unsupported = blocked = max_frequency_blocked = 0
    min_slack = first_blocked = first_max_frequency_blocked = None
    for family in families:
        frequencies = supported_frequencies(family, n)
        if not frequencies:
            unsupported += 1
            continue
        checked += 1
        slack, maximum_frequency_saturates = family_slack(family, frequencies)
        min_slack = slack if min_slack is None else min(slack, min_slack)
        if slack < 0:
            blocked += 1
            if first_blocked is None:
                first_blocked = family
        if not maximum_frequency_saturates:
            max_frequency_blocked += 1
            if first_max_frequency_blocked is None:
                first_max_frequency_blocked = family

    print(
        f"{label}: checked={checked}, no support={unsupported}, F2 obstructions={blocked}, "
        f"minimum best slack={min_slack}, max-frequency failures={max_frequency_blocked}",
        flush=True,
    )
    if first_blocked is not None:
        print_certificates(first_blocked, supported_frequencies(first_blocked, n))
    if first_max_frequency_blocked is not None and first_max_frequency_blocked != first_blocked:
        frequencies = supported_frequencies(first_max_frequency_blocked, n)
        print("  first max-frequency failure:")
        print_certificates(
            first_max_frequency_blocked,
            [(count, i) for count, i in frequencies if count == frequencies[0][0]],
        )


def print_certificates(family, frequencies):
    print("  rows:", family)
    for count, i in sorted(frequencies, key=lambda pair: pair[1]):
        graph = inclusion_graph(family, i)
        witness = hall_witness(graph, maximum_matching(graph))
        if witness is not None:
            left, right = witness
            print(f"  i={i}, frequency={count}: Hall subset {left} -> {right}")


def main():
    for n in range(6):
        census(f"Exhaustive n={n}", union_closed_families(n), n)

    witness = (7, 11, 15, 21, 23, 26, 27, 28, 29, 30, 31)
    frequencies = supported_frequencies(witness, 5)
    print("Five-cycle rows:", witness)
    for count, i in sorted(frequencies, key=lambda pair: pair[1]):
        graph = inclusion_graph(witness, i)
        matching = maximum_matching(graph)
        print(f"  i={i}, frequency={count}: matched {len(matching)}/{len(graph)}")
    census("Five-cycle witness", [witness], 5)

    for n in (6, 7):
        census(f"Random n={n} (seed={n})", random_families(n, 50_000, n), n)


if __name__ == "__main__":
    main()
