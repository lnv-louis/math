from itertools import combinations, combinations_with_replacement, product
from math import comb

from verify_polarity_stability import radial_213


def balanced(slots, total):
    a, b = divmod(total, slots)
    return slots*comb(a, 2)+a*b


def defects(rows, points):
    covered = set()
    for row in rows:
        pairs = set(combinations(sorted(row), 2))
        assert not covered & pairs
        covered.update(pairs)
    return set(combinations(sorted(points), 2))-covered


def verify_balancing():
    counts = 0
    for slots in range(1,7):
        for total in range(13):
            optimum = min(sum(comb(x, 2) for x in row)
                          for row in combinations_with_replacement(range(total+1),slots)
                          if sum(row) == total)
            assert optimum == balanced(slots, total)
            counts += 1
    print(f"Integer subset bound: balanced minimum agrees with exhaustive enumeration in {counts} cases.")


def verify_finite():
    cases = {(185,12): ((62,77,91),5), (185,13): ((48,62,75),2),
             (422,19): ((110,133,156),4), (423,19): ((111,134,157),4),
             (422,20): ((89,110,130),2), (423,20): ((90,110,131),2)}
    for (n,d), (expected, additions) in cases.items():
        observed = []
        for h in range(3):
            observed.append(max(L for L in range(1,n)
                                if any(balanced(L,j)+balanced(n-L,d*L-j) <= comb(L,2)
                                       for j in range(0,h*L+1,2))))
        assert tuple(observed) == expected
        defect_cap = n-1-d*(d-1)
        assert additions*d-comb(additions,2) <= defect_cap
        assert (additions+1)*d-comb(additions+1,2) > defect_cap
        print(f"N={n}, d={d}: sparse-set caps {tuple(observed)}; legal additions per label <= {additions}.")


def verify_decomposition():
    graph, cliques = radial_213()
    radial_defect = defects(graph, range(len(graph)))
    radial_pairs = {pair for clique in cliques for pair in combinations(sorted(clique),2)}
    assert radial_pairs <= radial_defect
    print(f"N=213 radial: one partition into {len(cliques)} cliques accounts for {len(radial_pairs)} defect pairs.")
    n = len(graph)
    subsets = cliques + [set(range(n//k)) for k in (2,3,4)]
    for subset in subsets:
        L = len(subset)
        counts = [len(row & subset) for row in graph]
        total = sum(counts)
        internal = sum(counts[v] for v in subset)
        missing = sum(u in subset and v in subset for u,v in radial_defect)
        variance = n*sum(count*count for count in counts)-total*total
        assert variance == n*(L*(L-1)+total-2*missing)-total*total
        assert (n*internal-L*total)**2 <= L*(n-L)*variance
    print(f"Checked the two-part variance bound on {len(subsets)} radial subsets.")
    order = 5
    coordinates = ([(1,y,z) for y,z in product(range(order), repeat=2)]
                   +[(0,1,z) for z in range(order)]+[(0,0,1)])
    plane = [{i for i,point in enumerate(coordinates)
              if sum(a*b for a,b in zip(point,line))%order == 0} for line in coordinates]
    assert all(len(row) == order+1 for row in plane)
    assert not defects(plane, range(len(plane)))
    old_points = set(range(len(plane)))-{3,9,13}
    old_lines = set(range(len(plane)))-{4,9,17}
    kept = [plane[i] & old_points for i in sorted(old_lines)]
    omitted = [plane[i] & old_points for i in set(range(len(plane)))-old_lines]
    predicted_cliques = {pair for row in omitted for pair in combinations(sorted(row),2)}
    assert len(predicted_cliques) == sum(comb(len(row),2) for row in omitted)
    assert predicted_cliques == defects(kept, old_points)
    edited = [row-{min(row)} if i%7 == 0 else row for i,row in enumerate(kept)]
    edits = sum(len(a^b) for a,b in zip(kept, edited))
    assert len(defects(edited, old_points)^predicted_cliques) == sum(
        len(a)-1 for a,b in zip(kept,edited) if a != b) <= order*edits
    print(f"Order-{order} plane: checked omitted-line defect cliques and pair changes under {edits} incidence edits.")


if __name__ == "__main__":
    verify_balancing()
    verify_finite()
    verify_decomposition()
