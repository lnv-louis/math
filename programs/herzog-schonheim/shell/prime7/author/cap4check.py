# Round 2: machine check of the numbers in Lemma CAP4 (hand proof in PRIME7.md, Lemma CAP4),
# from GAP's subgroup lists (export4.g). Q = A5xC4 or A5xC2^2, H = {12, 20, 30}, 30 in B.
#  (1) universal indices available: divisors used by subgroups, minus 1, 5 (coprime to 12), 240 (= 8*30);
#      those with a = 1 (subgroup contains the A5 factor) are exactly 2 and 4;
#      the rest sum (in points) to 150 <= 211 - 61.
#  (2) for each index-2 subgroup S: subgroups K <= S give Q-indices 2[S:K]; minus 4, 240 and
#      10 (= 2*5, [S:K] = 5 coprime to [S:K'] = 6 of the head-12 image) they sum to 70.
#  (3) no subgroup of order 20 lies in the A5 factor.
import sys
from math import gcd
for fn in sys.argv[1:]:
    with open(fn) as f: lines = f.read().split("\n")
    r, ns = map(int, lines[0].split())
    subs = [frozenset(map(int, lines[1 + i].split())) for i in range(ns)]
    A5 = [K for K in subs if len(K) == 60 and all(len(L) != 60 or L == K for L in subs if L <= K)]
    # the A5 factor = the unique perfect subgroup of order 60: the order-60 subgroup contained in every
    # order-120 subgroup (A5 x C2 type)
    o120 = [K for K in subs if len(K) == 120]
    F = [K for K in subs if len(K) == 60 and all(K <= S for S in o120)]
    assert len(F) == 1; F = F[0]
    idx = sorted({r // len(K) for K in subs} - {1})
    a1 = sorted({r // len(K) for K in subs if F <= K} - {1})
    avail = [h for h in idx if h not in (5, r) and gcd(h, 12) > 1 and gcd(h, 20) > 1 and gcd(h, 30) > 1]
    rest = [h for h in avail if h not in a1]
    print(fn, "indices:", idx, "a=1 indices:", a1)
    print("  a>1 universal indices:", rest, "points:", sum(r // h for h in rest))
    for S in [K for K in subs if len(K) == r // 2]:
        hs = sorted({2 * (len(S) // len(K)) for K in subs if K <= S} - {2, 4, 10, r})
        print("  index-2 subgroup: available h inside:", hs, "points:", sum(r // h for h in hs))
    print("  subgroups of order 20 inside the A5 factor:", sum(1 for K in subs if len(K) == 20 and K <= F))
