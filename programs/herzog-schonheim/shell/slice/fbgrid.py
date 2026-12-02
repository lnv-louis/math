"""FB(A5, 2^a 3^b) = W((LB u LC).Div(r0)) and the B-full Theorem-13 value FB*8/7 - 1/42 for r = 7 r0."""
from common import *
for a in range(0, 13):
    row = []
    for b in range(0, 9):
        r0 = 2 ** a * 3 ** b
        D = divisors(r0)
        fb = W({l * h for h in D for l in LB + LC})
        row.append(f"{float(fb * Fr(8, 7) - Fr(1, 42)):.4f}")
    print("a=%2d" % a, " ".join(row), flush=True)
