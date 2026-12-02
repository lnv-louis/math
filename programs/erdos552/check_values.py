from bisect import bisect_left
from math import isqrt


EXACT = dict(enumerate((
    4, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
), start=1))
EXACT.update({
    39: 46, 40: 47, 41: 49, 42: 49, 43: 51, 45: 53, 47: 55, 48: 56, 49: 57, 50: 58, 51: 59,
    **{n: n + 9 for n in (55, *range(57, 69), 70)},
    **{n: n + 10 for n in range(73, 83)},
    101: 112,
})
LIMIT = 92


def models(limit=LIMIT, exact=EXACT):
    def completions(f):
        n = len(f)
        if n > limit:
            yield tuple(f)
            return
        lower = n + (1 + isqrt(n - 1) if n <= 82 else 9)
        upper = min(f[-1] + 2, n + 2 + isqrt(n - 2))
        if n == 83:
            upper = min(upper, 93)
        if n == 87:
            lower = max(lower, 97)
        if n == 91 and exact.get(101, 0) >= 112:
            lower = max(lower, 101)
        a = bisect_left(f, n) - 1
        if a >= 1:
            upper = min(upper, 2 * n - a)
        if n in exact:
            lower = max(lower, exact[n])
            upper = min(upper, exact[n])
        for value in range(max(lower, f[-1]), upper + 1):
            f.append(value)
            yield from completions(f)
            f.pop()

    yield from completions([0, exact[1]])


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
    assert {n: min(s) for n, s in values.items() if len(s) == 1} == {
        n: value for n, value in EXACT.items() if n <= LIMIT
    }
    assert [n for n, s in jumps.items() if s == {0}] == [1, 41]
    assert [n for n, s in jumps.items() if s == {2}] == [2, 6, 10, 20, 27, 40, 42]
    return count, values, jumps


if __name__ == "__main__":
    count, values, jumps = census()
    print(f"{count} completions under the cited finite constraints")
    print("n: f(n) / outgoing jump (sets at unresolved indices)")
    for n in values:
        print(f"{n}: {sorted(values[n])} / {sorted(jumps.get(n, []))}")
