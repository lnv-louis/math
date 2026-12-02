from itertools import combinations, product

from verify_late_deficit import multiply


def switched_radial(r, modulus, q, s, h):
    table = [[multiply(a, b, r, modulus) for b in range(r)] for a in range(r)]
    assert all(len(set(row)) == r for row in table[1:])
    inv = [0] + [row.index(1) for row in table[1:]]
    points = {(x, y) for x, y in product(range(r), repeat=2) if x or y}
    axis = [(0, y) for y in range(1, r)]
    if r == q+2:
        third = [(x, x) for x in range(1, r)]
        removed = set(axis + [(x, 0) for x in range(1, r)] + third[s+1:])
        centers = third[:2*h]
        assert len(centers) <= s+1
    else:
        assert r == q+1
        removed = set(axis[:r-2-s])
        centers = [(x, 0) for x in range(1, 2*h+1)]
    points -= removed
    assert set(centers) <= points and len(points) == q*q+q+1+s
    host = {}
    for x, y in points:
        row = ({(a, table[inv[x]][1 ^ table[y][a]]) for a in range(r)} if x
               else {(inv[y], b) for b in range(r)})
        host[x, y] = row & points
    assert all(not host[x] & host[y] and x not in host[y] for x, y in combinations(centers, 2))
    graph = {x: set(row) for x, row in host.items()}
    switches = []
    touched = set()
    for x, y in zip(centers[::2], centers[1::2], strict=True):
        matching = [(u, v) for u in sorted(host[x]) for v in sorted(host[u] & host[y])]
        for u, v in matching:
            assert u != v and u not in touched and v not in touched
            touched.update((u, v))
            graph[u].remove(v)
            graph[v].remove(u)
        graph[x].add(y)
        graph[y].add(x)
        switches.append((x, y, matching))
    assert min(map(len, graph.values())) >= q-1
    for p, row in graph.items():
        assert p not in row and all(p in graph[v] for v in row)
        seen = set()
        for v in row:
            endpoints = graph[v] - {p}
            assert not seen & endpoints
            seen.update(endpoints)
    return host, graph, switches


def check_obstruction(host, graph, switches, dropped_points, dropped_lines):
    points = sorted(graph.keys() - dropped_points)
    lines = sorted(graph.keys() - dropped_lines)
    index = {p: i for i, p in enumerate(points)}
    line_masks = {v: sum(1 << index[p] for p in graph[v] & index.keys()) for v in lines}
    covered = {}
    addable = {}
    for p in points:
        row = graph[p] - dropped_lines
        mask = 0
        for v in row:
            mask |= line_masks[v]
        mask &= ~(1 << index[p])
        covered[p] = mask
        addable[p] = {v for v in lines if v not in row and not line_masks[v] & mask}
    x, y, matching = next((x, y, m) for x, y, m in switches
                          if not {x, y} & (dropped_points | dropped_lines))
    u, v = next((u, v) for u, v in matching if u in index and v in line_masks)
    assert not addable[u]
    others = {z for a, b, m in switches if (a, b) != (x, y) for edge in m for z in edge}
    partners = ((host[v] & index.keys()) - {u, y}) - others
    for z in partners:
        assert not addable[z] and z in graph[v]
        assert not covered[u] & (1 << index[z])
    d = len(graph[u] - dropped_lines)
    bound = d + len(partners) - 1
    print(f"N={len(graph)}, drop {len(dropped_points)}/{len(dropped_lines)} labels: "
          f"minimum degree {min(map(len, graph.values()))}; "
          f"degree {d} and {len(partners)} incompatible defect partners force plane order >= {bound}.")
    return bound, sum(map(len, addable.values()))


def verify_arithmetic():
    modulus = 4*9*49
    q = next(x for x in range(modulus) if x%4 == 0 and x%9 == 2 and x%49 == 5)
    assert q == 740
    for t in range(100):
        a = q+t*modulus
        assert (a+1)%4 == 1 and (a+1)%9 == 3
        assert (a+2)%4 == 2 and (a+2)%49 == 7
    print("Bruck–Ryser progression checked: q = 740 + 1764j excludes planes of orders q+1 and q+2.")


if __name__ == "__main__":
    host, graph, switches = switched_radial(16, 0b10011, 14, 2, 1)
    bound, addable = check_obstruction(host, graph, switches, set(), set())
    assert bound >= 24 and addable == 0
    host, graph, switches = switched_radial(32, 0b100101, 31, 2, 5)
    dp = {switches[0][0], switches[1][0]}
    dl = {switches[2][1], switches[3][1]}
    bound, _ = check_obstruction(host, graph, switches, dp, dl)
    assert bound >= 2*31-4-12
    verify_arithmetic()
