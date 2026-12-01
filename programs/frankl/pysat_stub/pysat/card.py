"""Local stand-in for python-sat: every cardinality encoding is dropped.

The repo generators then emit a subset of the F12 CNF (full row, union
closure, separation, lex-leaders, small-row clauses, missing row), which is
sound for deriving units.  Half-frequency is re-added semantically by the
caller.
"""


class EncType:
    totalizer = 0


class _Enc:
    def __init__(self, top_id):
        self.nv = top_id
        self.clauses = []


class CardEnc:
    @staticmethod
    def atmost(lits, bound, top_id, encoding=None):
        return _Enc(top_id)


class ITotalizer:
    def __init__(self, lits, ubound, top_id):
        raise RuntimeError("pair-cube overload counters are not used in F13")  # never called: encode() is not run
