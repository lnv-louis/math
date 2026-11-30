#!/usr/bin/env python3
"""Check fair-traversal certificates for GP(m, k) with k^2 = -1 mod m.

Vertices: u_i = i (outer), v_i = m + i (inner).  Each certificate lists
square positions x; the cycle is every rim edge except u_x u_{x+1},
u_{x+k} u_{x+k+1}, v_x v_{x+k}, v_{x+1} v_{x+k+1}, plus the spokes at
x, x+1, x+k, x+k+1.  The checker rebuilds that edge set from scratch.
"""

import argparse
from fractions import Fraction
import json


def edge(a, b):
    return (a, b) if a < b else (b, a)


def gp_edges(m, k):
    edges = set()
    for i in range(m):
        edges.add(edge(i, (i + 1) % m))
        edges.add(edge(m + i, m + (i + k) % m))
        edges.add(edge(i, m + i))
    return edges


def automorphisms(m, k):
    rho = [(v // m) * m + (v % m + 1) % m for v in range(2 * m)]
    sigma = [m + (k * v) % m if v < m else (k * (v - m)) % m for v in range(2 * m)]
    return rho, sigma


def edge_orbits(edges, maps):
    left, orbits = set(edges), []
    while left:
        start = left.pop()
        orbit, stack = {start}, [start]
        while stack:
            a, b = stack.pop()
            for g in maps:
                e = edge(g[a], g[b])
                if e not in orbit:
                    orbit.add(e)
                    stack.append(e)
        left -= orbit
        orbits.append(orbit)
    return orbits


def hamiltonian_cycle(n, cycle_edges):
    adj = [[] for _ in range(n)]
    for a, b in cycle_edges:
        adj[a].append(b)
        adj[b].append(a)
    if any(len(nb) != 2 for nb in adj):
        return None
    order, prev, cur = [0], None, 0
    while True:
        nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
        if nxt == 0:
            break
        order.append(nxt)
        prev, cur = cur, nxt
    return order if len(order) == n else None


def check(record):
    m, k, squares = record["m"], record["k"], record["squares"]
    if m < 5 or not 2 <= k < m or (k * k + 1) % m:
        raise ValueError(f"bad parameters {m},{k}")
    edges = gp_edges(m, k)
    if len(edges) != 3 * m:
        raise ValueError("GP edge set is not simple cubic")
    rho, sigma = automorphisms(m, k)
    for g in (rho, sigma):
        if sorted(g) != list(range(2 * m)) or {edge(g[a], g[b]) for a, b in edges} != edges:
            raise ValueError("map is not an automorphism")
    spokes = {edge(i, m + i) for i in range(m)}
    orbits = edge_orbits(edges, (rho, sigma))
    if sorted(map(len, orbits)) != [m, 2 * m] or spokes not in orbits:
        raise ValueError("edge orbits are not rim and spokes")
    removed, added = set(), set()
    for x in squares:
        a, b, c, d = x % m, (x + 1) % m, (x + k) % m, (x + k + 1) % m
        removed |= {edge(a, b), edge(c, d), edge(m + a, m + c), edge(m + b, m + d)}
        added |= {edge(i, m + i) for i in (a, b, c, d)}
    if len(removed) != 4 * len(squares) or len(added) != 4 * len(squares):
        raise ValueError("squares overlap")
    cycle = ((edges - spokes) - removed) | added
    if not removed <= edges - spokes or hamiltonian_cycle(2 * m, cycle) is None:
        raise ValueError("switched 2-factor is not a Hamiltonian cycle")
    s = len(added)
    # Path P2: cycle minus one rim edge, s spokes.  Path P1: outer path
    # u_1 ... u_{m-1} u_0, spoke u_0 v_0, inner path v_0 v_k ... , 1 spoke.
    if 3 * s < 2 * m - 1:
        raise ValueError("too few spokes")
    alpha, beta = 3 * s - (2 * m - 1), 2 * m - 4
    spoke_uses = alpha * 1 + beta * s
    rim_uses = alpha * (2 * m - 2) + beta * (2 * m - 1 - s)
    if Fraction(spoke_uses, m) != Fraction(rim_uses, 2 * m):
        raise ValueError("orbit averages differ")
    return s


def p1_is_path(m, k):
    order = list(range(1, m)) + [0] + [m + (j * k) % m for j in range(m)]
    edges = gp_edges(m, k)
    steps = [edge(a, b) for a, b in zip(order, order[1:])]
    return len(set(order)) == 2 * m and all(e in edges for e in steps) and \
        sum(1 for a, b in steps if abs(a - b) == m) == 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certificates")
    args = parser.parse_args()
    count = 0
    with open(args.certificates) as f:
        for line in f:
            record = json.loads(line)
            check(record)
            if not p1_is_path(record["m"], record["k"]):
                raise ValueError("one-spoke path failed")
            count += 1
    print(f"checked {count} GP certificates")


if __name__ == "__main__":
    main()
