from itertools import combinations, product
from math import prod


def split_group(moduli, invert):
    base = list(product(*(range(m) for m in moduli)))
    elements = [(a,e) for e in range(2) for a in base]
    index = {x: i for i,x in enumerate(elements)}
    return [[index[tuple((x+(-1 if e and invert else 1)*y)%m
                         for x,y,m in zip(a,b,moduli)),e^f]
             for b,f in elements] for a,e in elements]


def cyclic(m):
    return [[(u+v)%(2*m) for v in range(2*m)] for u in range(2*m)]


def quaternion():
    return [[(a+(-1)**e*b+2*e*f)%4+4*(e^f)
             for f in range(2) for b in range(4)]
            for e in range(2) for a in range(4)]


def verify(name, table, subgroup):
    n = len(table)
    m = len(subgroup)
    assert n == 2*m and 0 in subgroup
    assert all(table[a][b] == table[b][a] and table[a][b] in subgroup
               for a,b in product(subgroup,repeat=2))
    inverse = [row.index(0) for row in table]
    orbits = sorted({tuple(sorted({g,inverse[g]})) for g in range(1,n)})
    maximum = valid = 0
    for mask in range(1<<len(orbits)):
        generators = {g for i,orbit in enumerate(orbits) if mask>>i & 1 for g in orbit}
        rows = [sum(1<<row[g] for g in generators) for row in table]
        if any((a & b).bit_count() >= 2 for a,b in combinations(rows,2)):
            continue
        inside = len(generators & subgroup)
        outside = len(generators)-inside
        assert inside <= 2
        assert inside*(inside-1)+outside*(outside-1) <= m-1
        valid += 1
        maximum = max(maximum,len(generators))
    bound = max(a+b for a in range(min(2,m-1)+1) for b in range(m+1)
                if a*(a-1)+b*(b-1) <= m-1)
    assert maximum <= bound
    print(f"{name}: {1<<len(orbits)} sets, {valid} C4-free, maximum degree {maximum}, packing bound {bound}.")
    return 1<<len(orbits)


if __name__ == "__main__":
    total = sum(verify(f"C{2*m}",cyclic(m),set(range(0,2*m,2))) for m in range(2,10))
    total += sum(verify(f"D{2*m}",split_group((m,),True),set(range(m))) for m in range(2,10))
    for name, moduli, invert in (("C2^3",(2,2),False),("Dih(C3^2)",(3,3),True)):
        total += verify(name,split_group(moduli,invert),set(range(prod(moduli))))
    total += verify("Q8",quaternion(),set(range(4)))
    print(f"Checked {total} inverse-closed connection sets across 19 group presentations.")
