"""Exact SAT checks for the word-space step R1.H2 at r = 3.

W is a set of words in [m]^n with no three distinct words that, in every
coordinate, are all equal or pairwise distinct. Requires python-sat.
"""
import itertools

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153


def free_family(n, m, size, r=3):
    words = list(itertools.product(range(m), repeat=n))
    var = {w: i + 1 for i, w in enumerate(words)}
    clauses = [[-var[w] for w in t] for t in itertools.combinations(words, r)
               if all(len(set(c)) in (1, r) for c in zip(*t))]
    clauses.append([var[(0,) * n]])  # relabel letters so one word is 0...0
    card = CardEnc.atleast(list(var.values()), bound=size,
                           vpool=IDPool(start_from=len(words) + 1),
                           encoding=EncType.seqcounter)
    with Cadical153(bootstrap_with=clauses + card.clauses) as s:
        if not s.solve():
            return None
        model = set(s.get_model())
        return [w for w in words if var[w] in model]


def is_free(family, r=3):
    return not any(all(len(set(c)) in (1, r) for c in zip(*t))
                   for t in itertools.combinations(family, r))


if __name__ == "__main__":
    # A family of 5 words uses at most 5 letters per coordinate, so m = 5
    # decides n = 2 for every alphabet.
    for n, m, size in [(2, 5, 4), (2, 5, 5), (3, 3, 9), (3, 3, 10),
                       (3, 4, 12), (3, 4, 13)]:
        fam = free_family(n, m, size)
        assert fam is None or is_free(fam)
        print(f"n={n} m={m} size {size}:", "UNSAT" if fam is None else fam)
