from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd, isqrt, prod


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


def verify_odd_abelian_covers():
    checked = 0
    for n in (5,7,9):
        vertices = range(n)
        for a,b in combinations(range(1,n//2+1),2):
            def edge(u,v):
                return tuple(sorted((u%n,v%n)))

            squares = [(edge(x,x+a),edge(x+a,x+a+b),edge(x+b,x+a+b),
                        edge(x,x+b)) for x in vertices]
            edges = {e for square in squares for e in square}
            edge_bit = {e: 1<<i for i,e in enumerate(sorted(edges))}
            patterns = [sum(edge_bit[e] for e in square) for square in squares]
            assert all(pattern.bit_count() == 4 for pattern in patterns)
            for mask in range(1<<len(edges)):
                assert any((mask & pattern).bit_count()%2 == 0 for pattern in patterns)
            checked += (1<<len(edges))
    print(f"Odd cyclic quotients: all {checked} binary covers contain a lifted four-cycle.")


def verify_sparse_orbits():
    checked = 0
    for length in (3,4):
        cycles = (range(length),range(length,length+2),range(length+2,length+3))
        vertices = range(length+3)
        tau = {u: cycle[(i+1)%len(cycle)] for cycle in cycles for i,u in enumerate(cycle)}
        edge_orbits = set()
        for edge in combinations(vertices,2):
            orbit = set()
            while edge not in orbit:
                orbit.add(edge)
                edge = tuple(sorted(tau[u] for u in edge))
            edge_orbits.add(frozenset(orbit))
        for mask in range(1<<len(edge_orbits)):
            adj = [set() for _ in vertices]
            for i,orbit in enumerate(edge_orbits):
                if mask>>i & 1:
                    for u,v in orbit:
                        adj[u].add(v)
                        adj[v].add(u)
            if any(len(a & b) > 1 for a,b in combinations(adj,2)):
                continue
            for cycle in cycles:
                u_set = set(cycle)
                size = len(u_set)
                assert all(len(adj[u] & u_set) <= 2 for u in cycle)
                counts = [len(adj[v] & u_set) for v in vertices if v not in u_set]
                edges = sum(len(adj[u] - u_set) for u in cycle)
                assert edges == sum(counts)
                paths = sum(c*(c-1) for c in counts)
                assert paths == sum(len((adj[u] & adj[v]) - u_set)
                                    for u,v in permutations(cycle,2))
                assert edges**2 <= len(counts)*(edges+paths) <= len(counts)*(edges+size*(size-1))
                checked += 1
    for q in (11, 20, 740, 2504, 4268):
        for s in (1,2):
            n = q*q+q+1+s
            assert (q+4)*(q-2) > n-1
            a = 6*q+s-10
            largest = (a+isqrt(a*a+4*(q+2)*n))//2
            for size in (largest,largest+1):
                outside_bound = (q-3)**2*size <= (n-size)*(size+q+2)
                assert outside_bound == (size*size <= a*size+(q+2)*n) == (size == largest)
    print(f"Checked sparse-orbit packing on {checked} orbits of C4-free graphs with unequal cycle lengths.")


def primes_through(limit):
    sieve = bytearray(b"\1")*(limit+1)
    sieve[:2] = b"\0\0"
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p,flag in enumerate(sieve) if flag]


def factor(n, primes):
    assert primes[-1] >= isqrt(n) or n < (primes[-1]+1)**2
    factors = Counter()
    for p in primes:
        if p*p > n:
            break
        while n%p == 0:
            factors[p] += 1
            n //= p
    if n > 1:
        factors[n] += 1
    return factors


def verify_progression():
    count = 3000
    qmax = 740+1764*(count-1)
    primes = primes_through(qmax+100)
    a,b,c = 1555848,1306242,274171
    assert gcd(a,b,c) == 1 and b*b-4*a*c == -7*882**2
    assert factor(a,primes).keys() == {2,3,7} and all(c%p for p in (2,3,7))
    squares9 = {x*x%9 for x in range(9)}
    squares49 = {x*x%49 for x in range(49)}
    assert 3 not in {(x+y)%9 for x in squares9 for y in squares9}
    assert 7 not in {(x+y)%49 for x in squares49 for y in squares49}
    linear = packing = sufficient = 0
    cayley = Counter()
    vt = Counter()
    for j in range(count):
        q = 740+1764*j
        n = q*q+q+2
        assert n == 2*(a*j*j+b*j+c)
        assert (q%4,(q+1)%9,(q+2)%49) == (0,3,7)
        factors = factor(n,primes)
        assert prod(p**e for p,e in factors.items()) == n and factors[2] == 1
        p = max(factors)
        fibers = n//p
        linear += p >= q-1
        path_test = p > q+3 and excess(q,fibers) > 0
        small_quotient = (fibers+3)**2 <= q+10
        packing += path_test
        sufficient += small_quotient
        cayley["normal_sylow"] += p > q+3
        action_test = p > 4*q-1 and gcd(fibers,p-1) == 2
        if action_test:
            assert 2*fibers < q-1
        cayley["action"] += action_test
        cayley["extra_action"] += action_test and not path_test
        almost_prime_test = False
        if sum(factors.values()) == len(factors) <= 3:
            assert q*q < n-1 < (q+1)**2 and n%2 == 0
            assert (q+2)*(q+1) > n-1
            assert all(n != k*k-k*lam+1 for k in range(q-1,q+2) for lam in (0,1))
            if len(factors) == 2:
                cayley["prime"] += 1
                assert path_test
                almost_prime_test = True
            else:
                _,r,p = sorted(factors)
                assert (n//2-1) > 2*(q+1) and n-2*r > q+1
                if r <= 5:
                    assert path_test
                if (p-1)%r:
                    cayley["abelian"] += 1
                    almost_prime_test = True
                else:
                    t = (p-1)//r
                    assert (4*t*r+2)**2-2*t*(2*q+1)**2 == 14*t+4
                    if small_quotient:
                        assert path_test
                        cayley["small_quotient"] += 1
                        almost_prime_test = True
                    else:
                        assert q < 9*r*r and r != 7 and n%(r*r) == 2*r
                        cayley["exception"] += 1
                if not path_test:
                    if (p+1)%r == 0:
                        t = (p+1)//r
                        assert n%(r*r) == (-2*r)%(r*r)
                        assert (4*t*r-2)**2-2*t*(2*q+1)**2 == 14*t+4
                    if p == 2*r-1:
                        assert (4*r-1)**2-(2*q+1)**2 == 8
                    if p == 4*r-1:
                        assert (8*r-1)**2-2*(2*q+1)**2 == 15
                    # Being one away from a power of two is a superset of
                    # the two power-of-two exceptions in the odd classification.
                    odd_exception = (p == 2*r-1 or p == (r*r+1)//2
                                     or (p-1).bit_count() == 1 or (p+1).bit_count() == 1
                                     or (r,p) == (7,11))
                    if r%4 == p%4 == 3 and (p-1)%r and p != 4*r-1 and (r,p) not in ((7,11),(7,19)):
                        vt["all"] += 1
                    elif (p-1)%r and (p+1)%r and not odd_exception and not any(
                        isqrt(4*u-3)**2 == 4*u-3 for u in (r,p)
                    ):
                        vt["quasiprimitive"] += 1
                        root = isqrt(8*n+1)
                        if root*root == 8*n+1:
                            assert root*root-2*(2*q+1)**2 == 15
                        elif n > 2162:
                            vt["classified"] += 1
        cayley["union"] += path_test or action_test or almost_prime_test
        cayley["solvable"] += path_test or almost_prime_test
    assert 0 < sufficient <= packing < linear < count
    print(f"j=0..{count-1}: {linear} have P+(N) >= q-1; {packing} pass the exact packing test; "
          f"{sufficient} pass its simple sufficient bound.")
    print(f"j=0..{count-1}: {cayley['normal_sylow']} have p > q+3; "
          f"{cayley['action']} meet the conjugation-action criterion "
          f"({cayley['extra_action']} beyond the packing test).")
    print(f"Squarefree almost-prime cases: {cayley['prime']} prime, {cayley['abelian']} abelian semiprime, "
          f"{cayley['small_quotient']} exceptional semiprime handled by small quotient, "
          f"{cayley['exception']} remaining in this almost-prime argument.")
    print(f"Union of the tested large-prime, conjugation and almost-prime criteria: "
          f"{cayley['union']} Cayley exclusions.")
    print(f"Union of the large-prime and almost-prime criteria: "
          f"{cayley['solvable']} exclusions for solvable transitive actions.")
    print(f"Vertex-transitive: {packing} packing exclusions, {vt['all']} additional Cayley-order "
          f"exclusions, {vt['quasiprimitive']} further orders reduced to quasiprimitive actions.")
    print(f"Primitive and imprimitive action tables close {vt['classified']} of those "
          f"{vt['quasiprimitive']} further orders: {packing+vt['all']+vt['classified']} "
          "vertex-transitive exclusions in total.")

    q = 4268
    n = q*q+q+2
    assert max(factor(n,primes)) < q-1
    assert n//(431*919) == 46 and excess(q,46) > 0
    odd_primes = sorted(factor(n//2,primes))
    assert prod(odd_primes) == n//2
    for p in odd_primes:
        r,s = (x for x in odd_primes if x != p)
        assert all(d%p != 1 for d in (r,s,r*s))
    print("q=4268: the normal 431- and 919-subgroups together suffice; "
          "the odd-order index-two subgroup of every regular group is cyclic.")


def verify_lift_profile():
    q = 740+50*1764
    p,m = 14278723,554
    assert p > q+3 and p*m == q*q+q+2
    assert factor(p,primes_through(isqrt(p)+100)) == {p: 1}
    row = [0]+[160+(48 <= h <= 506) for h in range(1,m)]
    assert sum(row) == q-1 and row[1:] == row[:0:-1]
    paths = [sum(row[g]*row[(h-g)%m] for g in range(m)) for h in range(m)]
    returning, off_diagonal = paths[0]-sum(row), max(paths[1:])
    assert returning <= p-1 and off_diagonal <= p
    print(f"j=50 quotient profile: {returning} nonreturning paths in the starting fiber; "
          f"at most {off_diagonal} in any other fiber; p={p}.")


if __name__ == "__main__":
    verify_primes()
    verify_arithmetic()
    verify_involution()
    verify_odd_abelian_covers()
    verify_sparse_orbits()
    verify_progression()
    verify_lift_profile()
