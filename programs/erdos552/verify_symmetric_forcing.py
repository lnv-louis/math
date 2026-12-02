from itertools import combinations, combinations_with_replacement, permutations
from math import isqrt


def gap(q):
    def square_sum(n):
        return any(a*a+b*b == n for a in range(isqrt(n)+1) for b in range(a+1))

    return q%4 == 0 and not square_sum(q+1) and not square_sum(q+2)


def excess(q, b):
    return q*q - q*(b*b+6*b-1) + 4*b*b+3*b+2


def verify_primes():
    def prime(p):
        return p > 1 and all(p%d for d in range(2,isqrt(p)+1))

    covered = []
    for q in (20,68,76,92,132,140,740):
        n = q*q+q+2
        assert gap(q)
        eligible = [p for p in range(q,n//2+1) if n%p == 0
                    and prime(p) and excess(q,n//p) > 0]
        if eligible:
            assert len(eligible) == 1
            covered.append((q,eligible[0],n//eligible[0]))
    assert covered == [(20,211,2),(68,2347,2),(76,2927,2),
                       (132,8779,2),(140,9871,2),(740,274171,2)]
    assert all(p > q+3 for q,p,_ in covered)
    print(f"Checked vertex-transitive exclusions at Bruck–Ryser gaps (q, p, fibers): {covered}.")
    q = 740+2*1764
    assert gap(q) and q*q+q+2 == 2*23*431*919
    assert all(prime(p) and p < q-1 for p in (2,23,431,919))
    print(f"Checked failure of the large-prime hypothesis at progression member q={q}.")


def verify_arithmetic():
    checked = 0
    for q in range(4,23):
        n = q*q+q+2
        for b in range(2,9):
            d = q-3
            assert excess(q,b) == b*d*d - b*(b-1)*d -(b-1)*n + b*(b-1)
            if (b+3)**2 <= q+10:
                assert excess(q,b) > 0
            observed = min(sum(x*(x-1) for x in row)
                           for row in combinations_with_replacement(range(d+1),b-1)
                           if sum(row) == d)
            k,r = divmod(d,b-1)
            assert observed == (b-1)*k*(k-1)+2*r*k
            assert (b-1)*observed >= d*d-(b-1)*d
            checked += 1
    print(f"Checked the quotient packing lower bound on {checked} exhaustive integer row cases.")


def verify_involution():
    elements = range(6)
    tau = tuple(u^1 for u in elements)
    centralizer = [p for p in permutations(elements)
                   if all(p[tau[u]] == tau[p[u]] for u in elements)]
    edge_orbits = {frozenset((e, tuple(sorted((tau[e[0]],tau[e[1]])))))
                   for e in combinations(elements,2)}
    for mask in range(1<<len(edge_orbits)):
        edges = set().union(*(orbit for i,orbit in enumerate(edge_orbits) if mask>>i & 1))
        degree = sum(0 in edge for edge in edges)
        if degree < 3 or degree%2 == 0:
            continue
        reached = {p[0] for p in centralizer
                   if all(tuple(sorted((p[u],p[v]))) in edges for u,v in edges)}
        if len(reached) == len(elements):
            adj = [{v for v in elements if tuple(sorted((u,v))) in edges} for u in elements]
            assert any(len(a & b) >= 2 for a,b in combinations(adj,2))
    print(f"Checked all {1<<len(edge_orbits)} invariant graphs on three two-point fibers for the central-involution obstruction.")


if __name__ == "__main__":
    verify_primes()
    verify_arithmetic()
    verify_involution()
