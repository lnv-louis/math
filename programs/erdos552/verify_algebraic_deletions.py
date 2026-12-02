from itertools import combinations, product
from math import isqrt, prod, sqrt
from random import Random


def parents(q):
    field = range(q)
    nonzero = range(1, q)
    affine = list(product(field, repeat=2))
    directions = [(1, x) for x in field] + [(0, 1)]
    points = [(1, x, y) for x, y in affine] + [(0, *v) for v in directions]
    yield ("polarity", q+1, points,
           lambda a, b: sum(x*y for x, y in zip(a, reversed(b))) % q == 0, ())
    yield ("planar", q, affine,
           lambda a, b: (a[1]+b[1]-(a[0]+b[0])**2) % q == 0,
           (lambda a: a[0],))

    # The theta-coefficient of a product, using theta^2 in F_q.
    yield ("Bose", q, [v for v in affine if v != (0, 0)],
           lambda a, b: (a[0]*b[1]+a[1]*b[0]) % q == 1,
           (lambda a: (a[0]*pow(a[1], -1, q) % q) if a[1] else q,))
    yield ("vector", q, [v for v in affine if v != (0, 0)],
           lambda a, b: (a[0]*b[0]+a[1]*b[1]) % q == 1,
           (lambda a: (a[0]*pow(a[1], -1, q) % q) if a[1] else q,))
    yield ("Ruzsa", q-1, list(product(nonzero, field)),
           lambda a, b: (a[0]*b[0]-a[1]-b[1]) % q == 0,
           (lambda a: a[0], lambda a: a[1]))
    yield ("Hughes", q-2, list(product(nonzero, repeat=2)),
           lambda a, b: (a[0]*b[0]+a[1]*b[1]) % q == 1,
           (lambda a: a[0], lambda a: a[1],
            lambda a: a[0]*pow(a[1], -1, q) % q))


def check_parent(q, d, vertices, adjacent, keys, rng):
    v = len(vertices)
    rows = {a: {b for b in vertices if adjacent(a, b)} for a in vertices}
    parts = []
    for key in keys:
        by_key = {}
        for a in vertices:
            by_key.setdefault(key(a), []).append(a)
        parts.append(list(by_key.values()))
    assert d+len(parts)-1 == q
    for a in vertices:
        assert len(rows[a]) == d
        for b in vertices:
            assert (b in rows[a]) == (a in rows[b])
            missing = sum(key(a) == key(b) for key in keys)
            assert a == b or missing <= 1
            assert len(rows[a] & rows[b]) == q*(a == b)+1-missing

    subsets = [rng.sample(vertices, rng.randrange(1, v+1)) for _ in range(30)]
    if q == 3:
        subsets = (u for n in range(1, v+1) for u in combinations(vertices, n))
    moments = 0
    for u in subsets:
        n = len(u)
        retained = set(u)
        z = {a: len(rows[a] & retained) for a in vertices}
        assert sum(z.values()) == d*n
        occupancy = sum(sum(x in retained for x in c)**2 for p in parts for c in p)
        assert sum(i*i for i in z.values()) == q*n+n*n-occupancy
        loops = sum(a in rows[a] for a in retained)
        simple_degree_sum = sum(z[a] for a in retained)-loops
        assert simple_degree_sum <= d*n*n/v+sqrt(q)*n*(1-n/v)-loops+1e-9
        moments += 1

    deletions = 0
    for partition in parts:
        for part in partition:
            for t in range(len(part)+1):
                removed = set(part[:t])
                survivors = set(vertices)-removed
                assert all(len(rows[a] & removed) <= 1 for a in survivors)
                assert min(len((rows[a] & survivors)-{a}) for a in survivors) >= d-2
                deletions += 1
    if not parts:
        tangent = [(1, 0, 0)] + [a for a in vertices if a[2] == 0 and a != (1, 0, 0)]
        assert len(tangent) == q+1
        for t in range(len(tangent)+1):
            survivors = set(vertices)-set(tangent[:t])
            assert min(len((rows[a] & survivors)-{a}) for a in survivors) >= q-1
            deletions += 1
    return moments, deletions


def check_windows():
    for q in (3, 5, 7, 11, 37):
        band = set()
        for low, high in ((q*q-3*q+2, (q-1)**2), (q*q-2*q, q*q-q),
                          (q*q-q, q*q-1), (q*q, q*q+q+1)):
            band.update(range(low, high+1))
        assert band == set(range(q*q-3*q+2, q*q+q+2))

    offsets = range(-6, 7)
    primes = [n for n in range(2, 110) if all(n % d for d in range(2, isqrt(n)+1))]
    primes = primes[:2*len(offsets)]
    moduli = [a*b for a, b in zip(primes[::2], primes[1::2], strict=True)]
    modulus = prod(moduli)
    m = sum(-i*(modulus//p)*pow(modulus//p, -1, p)
            for i, p in zip(offsets, moduli, strict=True)) % modulus + modulus
    assert all((m+i) % p == 0 for i, p in zip(offsets, moduli, strict=True))
    return len(moduli)


if __name__ == "__main__":
    rng = Random(552)
    moments = deletions = count = 0
    for q in (3, 5, 7, 11):
        for _, d, vertices, adjacent, keys in parents(q):
            m, t = check_parent(q, d, vertices, adjacent, keys, rng)
            count += 1
            moments += m
            deletions += t
    print(f"Checked adjacency-square identities for {count} parents and moments for {moments} subsets.")
    print(f"Checked {deletions} structured deletions and a {check_windows()}-offset CRT prime-power gap.")
