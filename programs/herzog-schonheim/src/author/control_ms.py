"""Control: coprime-only filter on n < 1440 should reproduce the Margolis-Schnabel order lists
(orders with a profile whose overall gcd is divisible by 2 or 3)."""
import sys, signal
from math import gcd
from functools import reduce
import profiles as P
P.bad_new = lambda D, d: any(gcd(a, d) == 1 for a in D)
ms2 = {240, 360, 480, 720, 840, 960, 1008, 1080, 1200, 1320, 1344}
ms3 = {360, 540, 720, 1080, 1260}
got2, got3, other, slow = set(), set(), set(), []
class TO(Exception): pass
def h(s, f): raise TO()
signal.signal(signal.SIGALRM, h)
for n in range(3, 1440):
    signal.alarm(60)
    try:
        L = P.profiles(n)
    except TO:
        slow.append(n); continue
    finally:
        signal.alarm(0)
    for p in L:
        g = reduce(gcd, p)
        if g % 2 == 0: got2.add(n)
        if g % 3 == 0: got3.add(n)
        if g % 2 and g % 3: other.add(n)
print("gcd even orders", sorted(got2), "match MS:", got2 == ms2)
print("gcd 3 orders", sorted(got3), "match MS:", got3 == ms3)
print("gcd coprime to 6 orders", sorted(other))
print("timeouts", slow)
