from pathlib import Path
import sys

from gap20 import check_graph, polarity, stats
from verify_plane_embedding import check_obstruction, switched_radial


def check_completion():
    host, graph, switches = switched_radial(16, 0b10011, 14, 1, 1)
    for rows in (host, graph):
        small = sum(len(row) == 13 for row in rows.values())
        assert small > 1
        print(f"s=1, N=212: {small} lines of size 13; "
              "after dropping one line label a short line still needs at least 3/4 new incidences.")
    bound, addable = check_obstruction(host, graph, switches, set(), set())
    assert bound >= 24 and addable == 0
    host, graph, switches = switched_radial(32, 0b100101, 31, 1, 3)
    dropped = {switches[0][0]}
    bound, _ = check_obstruction(host, graph, switches, dropped, dropped)
    assert bound >= 2*31-4-6


def check_checkpoints(path):
    for r in (23, 25):
        for n in (422, 423):
            matches = sorted(path.glob(f"{n}-{r}*"))
            assert matches
            for candidate in matches:
                if not candidate.name.endswith((".edges", ".best")):
                    continue
                degree, deficit = stats(candidate, n)
                print(f"{candidate.name}: C4-free, minimum degree {degree}, total deficit {deficit}.")
    for candidate in sorted(path.glob("lift-42[23]-*-*-*.edges")):
        _, n, f, base, _ = candidate.stem.split("-")
        degree, deficit = stats(candidate, int(n), int(f), base == "simple")
        print(f"{candidate.name}: verified cyclic lift, C4-free, minimum degree {degree}, "
              f"total deficit {deficit}.")


def check_six_lines():
    adj = polarity(23)
    absolute = {v for v, row in enumerate(adj) if len(row) == 23}
    labels = {447, 255, 258, 515, 173, 439}
    union = set().union(*(adj[v] | ({v} & absolute) for v in labels))
    assert len(union) == 131 and labels <= union
    restore = max(union - absolute - labels)
    for n, removed in ((422, union), (423, union - {restore})):
        keep = sorted(set(range(len(adj))) - removed)
        index = {v: i for i, v in enumerate(keep)}
        graph = [{index[w] for w in adj[v] - removed} for v in keep]
        d, deficit = check_graph(graph)
        assert len(keep) == n and d == 18
        print(f"Six-line certificate: N={n}, minimum degree {d}, total deficit {deficit}, no C4.")


if __name__ == "__main__":
    for n in (422, 423):
        v = 25*25+25+1
        assert 26*n+5*(v-n) < 19*v
    print("Order-25 polarity deletion bound excludes degree 19 at both 422 and 423.")
    check_six_lines()
    check_completion()
    if len(sys.argv) == 2:
        check_checkpoints(Path(sys.argv[1]))
