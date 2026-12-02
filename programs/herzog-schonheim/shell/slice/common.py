"""Shared helpers (exact rationals). Own code for a5all."""
from fractions import Fraction as Fr
from math import gcd
import sys
sys.path.insert(0, '.')
from union import upsets, phi, factor  # read-only reuse

LB = [6, 12]
LC = [10, 15, 20, 30, 60]
LA = [5]


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def sigma(n):
    return sum(divisors(n))


def pi(r, D):
    return Fr(sum(phi(r // g) for g in D), r)


def shell(A, B, U):
    return {5 * h for h in A} | {l * h for h in B for l in LB} | {l * h for h in U for l in LC}


def W(S):
    return sum((Fr(1, d) for d in S), Fr(0))
