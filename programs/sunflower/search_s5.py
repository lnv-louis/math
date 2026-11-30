"""Bounded greedy search for a 3-free family of more than 3**5 words."""

from itertools import chain, combinations, product
from random import Random


def greedy(alphabet, order, initial=()):
    family = []
    forbidden = set()
    for word in chain(initial, order):
        if word in forbidden:
            continue
        forbidden.add(word)
        for other in family:
            choices = ((a,) if a == b else tuple(x for x in alphabet if x not in (a, b))
                       for a, b in zip(word, other))
            forbidden.update(product(*choices))
        family.append(word)
    return family


def is_free(family):
    return not any(all(len(set(column)) != 2 for column in zip(*triple))
                   for triple in combinations(family, 3))


def search(m, trials):
    rng = Random(5)
    alphabet = range(m)
    words = list(product(alphabet, repeat=5))
    triples = [
        (0, 0, 0), (0, 2, 3), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 3, 3),
        (2, 0, 0), (2, 2, 3), (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 3, 0),
    ]
    best = [left + right for left in triples for right in product(range(2), repeat=2)]
    assert is_free(best)
    for trial in range(trials):
        rng.shuffle(words)
        initial = (rng.sample(best, len(best) * 3 // 4) if trial % 2 == 0 else [])
        family = greedy(alphabet, words, initial)
        assert len(family) == len(set(family)) and is_free(family)
        if len(family) > len(best):
            best = family
    return best


if __name__ == "__main__":
    trials = 32
    for m in (4, 5, 6, 7):
        best = search(m, trials)
        print(f"n=5 m={m}: best {len(best)} of target 244 ({trials} trials)")
        if len(best) > 3**5:
            print(best)
