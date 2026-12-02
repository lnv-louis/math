"""Controls for vprof: (a) gcd-only filter must find profiles at 240 (Ginosar/MS say they exist);
(b) MS Lemma 2.6 lists: orders < 1440 with a gcd-only profile of even gcd / gcd divisible by 3."""
import vprof as V
from math import gcd
from functools import reduce
V.ok_add = lambda D, d: all(gcd(a, d) > 1 for a in D)
ev, th, oth = set(), set(), set()
for n in range(3, 1440):
    for p in V.search(n):
        g = reduce(gcd, p)
        if g % 2 == 0: ev.add(n)
        if g % 3 == 0: th.add(n)
        if g % 6 and g % 2 and g % 3: oth.add(n)
print("even", sorted(ev)); print("three", sorted(th)); print("other", sorted(oth))
print("MS even match", ev == {240, 360, 480, 720, 840, 960, 1008, 1080, 1200, 1320, 1344})
print("MS three match", th == {360, 540, 720, 1080, 1260})
