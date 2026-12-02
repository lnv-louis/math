from itertools import combinations
from pathlib import Path

from verify_deletion_screen import host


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


def repair_bounds():
    bounds = {}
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
        bounds[n] = min(map(len, adj))
    return bounds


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
    check_er13()
    print("N=184: checked a C4-free sum graph of minimum degree 11.")
    print("N=197,199,201,203,204,205,206,208: checked minimum-degree-12 witnesses.")
    print("N=188,189,191: checked repaired sum graphs of minimum degree 12.")
    print("ER_13: checked defect pairs, absolute-point incidences, and the t=0..4 obstruction thresholds.")
