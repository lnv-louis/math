from itertools import combinations, product
from pathlib import Path

from verify_deletion_screen import host


def noncyclic184():
    marks = {(0, 3, 1), (2, 2, 1), (2, 3, 0), (3, 1, 0), (5, 1, 0), (7, 3, 1),
             (8, 1, 0), (10, 0, 1), (12, 1, 1), (12, 2, 1), (16, 0, 1), (19, 3, 1)}
    group = list(product(range(23), range(4), range(2)))

    def subtract(a, b):
        return tuple((x-y) % m for x, y, m in zip(a, b, (23, 4, 2)))

    assert len({subtract(a, b) for a in marks for b in marks if a != b}) == 132
    index = {g: i for i, g in enumerate(group)}
    adj = [{index[subtract(a, g)] for a in marks} for g in group]
    assert len(adj) == 184 and all(len(row) == 12 and v not in row for v, row in enumerate(adj))
    assert all(v in adj[u] for v, row in enumerate(adj) for u in row)
    assert all(len(a & b) <= 1 for a, b in combinations(adj, 2))
    return adj


def check_rooted184(adj):
    for v, neighbors in enumerate(adj):
        matched = {u for u in neighbors if adj[u] & neighbors}
        branches = {u: adj[u] - neighbors - {v} for u in neighbors}
        assert all(len(branch) == 11 - (u in matched) for u, branch in branches.items())
        assert all(not (a & b) for a, b in combinations(branches.values(), 2))
        far = set(range(len(adj))) - neighbors - {v} - set().union(*branches.values())
        assert len(far) == 39 + len(matched)
        assert len(far) + len(neighbors - matched) == 51
        for u in matched:
            partner, = adj[u] & neighbors
            assert all(not (adj[w] & branches[partner]) for w in branches[u])
        for w in far:
            assert len(adj[w] & far) == 12 - sum(bool(adj[w] & b) for b in branches.values())


def sidon_bounds():
    bounds = {}
    for row in Path(__file__).with_name("above_polarity_sidon.tsv").read_text().splitlines()[1:]:
        n, marks = row.split("\t")
        n = int(n)
        marks = list(map(int, marks.split(",")))
        assert len(marks) == len(set(marks)) and all(0 <= a < n for a in marks)
        differences = {(a-b) % n for a in marks for b in marks if a != b}
        assert len(differences) == len(marks)*(len(marks)-1)
        adj = [{(a-v) % n for a in marks} - {v} for v in range(n)]
        assert all(len(a & b) <= 1 for a, b in combinations(adj, 2))
        bounds[n] = min(map(len, adj))
    return bounds


def repaired_graphs():
    for row in Path(__file__).with_name("above_polarity_repairs.tsv").read_text().splitlines()[1:]:
        n, marks, deleted = row.split("\t")
        n = int(n)
        marks = list(map(int, marks.split(",")))
        assert len(marks) == len(set(marks)) and all(0 <= a < n for a in marks)
        adj = [{(a-v) % n for a in marks} - {v} for v in range(n)]
        for group in deleted.split(";"):
            a, endpoints = group.split(":")
            a = int(a)
            assert a in marks
            for u in map(int, endpoints.split(",")):
                assert 0 <= u < n
                v = (a-u) % n
                adj[u].remove(v)
                adj[v].remove(u)
        assert all(len(a & b) <= 1 for a, b in combinations(adj, 2))
        yield n, adj


def repair_bounds():
    return {n: min(map(len, adj)) for n, adj in repaired_graphs()}


def check_order185():
    adj = dict(repaired_graphs())[188]
    removed = {0, 2, 26}
    assert all(not (adj[u] & adj[v]) for u, v in combinations(removed, 2))
    kept = [row - removed for u, row in enumerate(adj) if u not in removed]
    assert len(kept) == 185 and min(map(len, kept)) == 11


def check_er13():
    q = 13
    adj = host("polarity", q)
    absolute = {u for u, row in enumerate(adj) if len(row) == q}
    assert len(adj) == q*q+q+1 and len(absolute) == q+1
    assert all(len(row) == q+1 and len(row & absolute) <= 2
               for u, row in enumerate(adj) if u not in absolute)
    for u, v in combinations(range(len(adj)), 2):
        assert not (u in absolute and v in absolute and v in adj[u])
        assert bool(adj[u] & adj[v]) == (not (v in adj[u] and
                                              (u in absolute or v in absolute)))
    for t in range(5):
        m = q - 1 - t
        assert m > max(3, t + 3, t*(t-1)//2)
        assert 2*m > q + 2


if __name__ == "__main__":
    bounds = sidon_bounds()
    assert bounds == {184: 11, 197: 12, 199: 12, 201: 12, 203: 12,
                      204: 12, 205: 12, 206: 12, 208: 12}
    assert repair_bounds() == {188: 12, 189: 12, 191: 12}
    check_order185()
    check_rooted184(noncyclic184())
    check_er13()
    print("N=184: checked a 12-regular C4-free noncyclic sum graph and all 184 rooted layouts.")
    print("N=184: checked a C4-free cyclic sum graph of minimum degree 11.")
    print("N=197,199,201,203,204,205,206,208: checked minimum-degree-12 witnesses.")
    print("N=188,189,191: checked repaired sum graphs of minimum degree 12.")
    print("N=185: checked minimum degree 11 after deleting 0, 2, 26 from the order-188 repair.")
    print("ER_13: checked defect pairs, absolute-point incidences, and the t=0..4 obstruction thresholds.")
