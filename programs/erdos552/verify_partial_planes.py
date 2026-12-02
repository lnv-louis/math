import json
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

from verify_algebraic_deletions import parents


def complete(q, rows, parts):
    n, b = len(rows), len(parts)
    assert (n, b) in {(q*q, q), (q*q-1, q+1)}
    v = n+b+1
    partition = {i: j for j, part in enumerate(parts) for i in part}
    assert sorted(partition) == list(range(n))
    result = [row | {n+partition[i]} for i, row in enumerate(rows)]
    missed_parts = []
    for part in parts:
        missed = [{i for i, p in enumerate(parts) if not rows[x] & p} for x in part]
        assert all(m == missed[0] for m in missed)
        assert len(missed[0]) == b-q
        missed_parts.append(missed[0])
        result.append(part | {n+i for i in missed[0]} | {v-1})
    result.append(set(range(n, v-1)) | ({v-1} if b == q else set()))
    assert all((i in missed_parts[j]) == (j in missed_parts[i])
               for i, j in permutations(range(b), 2))
    assert v == q*q+q+1
    assert [row & set(range(n)) for row in result[:n]] == rows
    assert all(len(row) == q+1 and all(i in result[j] for j in row)
               for i, row in enumerate(result))
    assert all(len(a & b) == 1 for a, b in combinations(result, 2))
    assert sum(i in row for i, row in enumerate(result)) >= q+1


if __name__ == "__main__":
    count = 0
    for q in (3, 5, 7, 11):
        for label, d, vertices, adjacent, keys in parents(q):
            if label not in ("planar", "Bose", "vector"):
                continue
            assert d == q and len(keys) == 1
            partition = {}
            for i, a in enumerate(vertices):
                partition.setdefault(keys[0](a), set()).add(i)
            rows = [{j for j, b in enumerate(vertices) if adjacent(a, b)} for a in vertices]
            complete(q, rows, list(partition.values()))
            count += 1
    print(f"Verified {count} polarity completions, including all row intersections and the retained incidences.")

    edges = json.loads(Path(__file__).with_name("min-degree-sat-witnesses.json")
                       .read_text())["27"]
    rows = [set() for _ in range(27)]
    for i, j in edges:
        rows[i].add(j)
        rows[j].add(i)
    assert Counter(map(len, rows)) == {5: 24, 6: 3}
    assert all(len(a & b) <= 1 for a, b in combinations(rows, 2))
    leave = {a: {b for b in range(27) if a != b and not rows[a] & rows[b]}
             for a in range(27)}
    assert {9, 15} <= leave[1] and 15 not in leave[9]
    assert sum(map(len, leave.values())) == 132
    assert all(any(rows[i] & rows[j] for j in rows[i]) for i in range(27))
    print("Verified the order-27 leave has 66 edges and induced path 9–1–15; every vertex lies in a triangle.")
