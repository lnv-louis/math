"""Negative control for Lemma N at r = 2520: exact Theorem-10 ratio at U = up{2}, A = empty, B = U."""
from common import *
r = 2520
U = {g for g in divisors(r) if g % 2 == 0}
q = W(shell(set(), U, U)) / max(pi(r, U), pi(r, set()) + pi(r, U))
print("2520, U=up{2}, A=0, B=U: ratio", q, float(q), "| R(1260) full-B:", W(shell(set(), set(divisors(1260)), set(divisors(1260)))))
