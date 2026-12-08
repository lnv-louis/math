"""Checks for STAR_VALUES.md: f(83) = 93, f(102) = 113, f(51) <= 59, where f(n) = R(C4, K_{1,n}).

Part 1 (pure Python): witness92.edges and witness112.edges are C4-free, 9- and 10-regular.
Part 2 (needs sympy): P_d(c - x^2) is irreducible over Q for all d <= N, except where it splits off x -+ 3,
where P_d is the minimal polynomial of 2cos(2*pi/d). Cases (c, N) = (9, 93) and (7, 59).

Run: python3 -B check_values.py
"""
import itertools, os

HERE = os.path.dirname(os.path.abspath(__file__))

def check_witness(name, n, k):
    adj = {}
    edges = set()
    for line in open(os.path.join(HERE, name)):
        u, v = map(int, line.split())
        assert u != v and (min(u, v), max(u, v)) not in edges
        edges.add((min(u, v), max(u, v)))
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    assert sorted(adj) == list(range(n))
    assert all(len(adj[v]) == k for v in adj)
    assert all(len(adj[a] & adj[b]) <= 1 for a, b in itertools.combinations(range(n), 2))
    print(f"{name}: {n} vertices, {len(edges)} edges, {k}-regular, C4-free")

def check_irreducible(c, N):
    from sympy import symbols, cos, pi, minimal_polynomial, expand, factor_list
    x, y = symbols("x y")
    split = []
    for d in range(1, N + 1):
        p = minimal_polynomial(2 * cos(2 * pi / d), y)
        fl = factor_list(expand(p.subs(y, c - x**2)), x)[1]
        if len(fl) != 1 or fl[0][1] != 1:
            split.append((d, sorted(str(f) for f, _ in fl)))
    assert split in ([(4, ["x + 3", "x - 3"])], [(2, ["x + 3", "x - 3"])]), split
    print(f"P_d({c} - x^2), d <= {N}: irreducible except d = {split[0][0]}: (x - 3)(x + 3)")

check_witness("witness92.edges", 92, 9)
check_witness("witness112.edges", 112, 10)
try:
    import sympy  # noqa: F401
except ImportError:
    print("sympy not installed: Part 2 skipped")
else:
    check_irreducible(9, 93)
    check_irreducible(7, 59)
