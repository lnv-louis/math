from itertools import product
from math import isqrt


EXACT = dict(enumerate((
    4, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
), start=1))
EXACT.update({
    40: 47, 41: 49, 43: 51, 45: 53, 47: 55, 48: 56, 49: 57, 50: 58,
    **{n: n + 9 for n in (55, *range(57, 69), 70)},
    **{n: n + 10 for n in range(73, 83)},
})
LIMIT = 82


def models():
    unknown = sorted(set(range(1, LIMIT + 1)) - EXACT.keys())
    for offsets in product((0, 1), repeat=len(unknown)):
        f = EXACT | {n: n + 1 + isqrt(n - 1) + d for n, d in zip(unknown, offsets)}
        if not all(n + 1 + isqrt(n - 1) <= f[n] <= n + 2 + isqrt(n - 2)
                   for n in range(2, LIMIT + 1)):
            continue
        if not all(0 <= f[n + 1] - f[n] <= 2 for n in range(1, LIMIT)):
            continue
        if all(f[a] >= a + b or f[a + b] <= a + 2 * b
               for a in range(1, LIMIT) for b in range(1, LIMIT + 1 - a)):
            yield f


def census():
    values = {n: set() for n in range(1, LIMIT + 1)}
    jumps = {n: set() for n in range(1, LIMIT)}
    count = 0
    for f in models():
        count += 1
        for n in values:
            values[n].add(f[n])
        for n in jumps:
            jumps[n].add(f[n + 1] - f[n])
    assert count
    assert {n: min(s) for n, s in values.items() if len(s) == 1} == EXACT
    assert [n for n, s in jumps.items() if s == {0}] == [1]
    assert [n for n, s in jumps.items() if s == {2}] == [2, 6, 10, 20, 27, 40]
    return count, values, jumps


if __name__ == "__main__":
    count, values, jumps = census()
    print(f"{count} completions under the cited finite constraints")
    print("n: f(n) / outgoing jump (sets at unresolved indices)")
    for n in values:
        print(f"{n}: {sorted(values[n])} / {sorted(jumps.get(n, []))}")
