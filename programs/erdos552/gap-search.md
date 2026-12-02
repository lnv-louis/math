# Heuristic search inside three prime-power gaps

These are finite lower-bound witnesses, not claims of optimal minimum
degree. The test orders are \(N=k^2\) for \(k=14,15,24,34,35,36\);
respectively \(k\) lies in the prime-power gap \((13,16),(23,25)\),
or \((32,37)\). The baseline uses the next prime-power plane in each
case. The file gap-results.csv gives the six independently verified rows.

For each order the search generates 24 vertex-deletion samples
(uniform-random and greedy), plus 12 line-pencil deletion samples.
In the latter, delete points on a pencil through an absolute point
\(P\), including all of its tangent \(P^\perp\); keep enough points
off the tangent to reach the requested order. A survivor's polar
line cannot be one of the selected lines because every such line's
pole lies on the removed tangent. Hence it loses at most one
neighbor per selected line. This gives stronger baselines than
the uniform or greedy deletion samples on five of the six orders.

Run eight 120,000-proposal anneals from the top baseline samples
at each order. Propose a new edge at a low-degree vertex, list
every length-three path it would close, and greedily remove old
edges hitting those paths. Skip proposals with more than eight
paths; periodically allow a random deletion to leave the starting
configuration. Keep the best score (minimum degree, edge count)
lexicographically. The best result at each order was the baseline
itself, despite accepting repaired insertions during all six runs.
This is a dead end for these local moves and search budgets, not a
general upper bound. At \(N=225\) the achieved degree 14 also meets
the spectral upper bound for any deletion-only seed from \(q=16\).

Reproduce with:

    clang++ -O3 -std=c++20 -Wall -Wextra -pedantic gap_search.cpp -o gap_search
    for case in '196 16' '225 16' '576 25' '1156 37' '1225 37' '1296 37'; do
        ./gap_search $case 24 120000
    done
    python3 verify_gap.py > gap-results.csv

The search writes a baseline and best edge list per order. The
Python verifier independently checks that every pair has at most
one common neighbor, computes minimum degree and edge counts,
and converts a witness of order \(N\) and degree \(d\) into
\(R(C_4,K_{1,N-d})\ge N+1\).
