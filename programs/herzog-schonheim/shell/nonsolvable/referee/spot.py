# Referee item 5: 10 random non-split closures (seed 274), each re-checked against its cited theorem's scope
# with the referee's own code (ref_check.py, crit.py), plus the T6 pairs on new lattice runs and the T11LP pair.
import io, random, contextlib
from fractions import Fraction as Fr
with contextlib.redirect_stdout(io.StringIO()):
    import ref_check as R
    import crit as C
rng = random.Random(274)
cand = [(n, F, "S1") for (n, F) in sorted(R.s1)] + [(n, F, r) for (n, F), r in sorted(R.cen.items()) if r != "OPEN"]
pick = rng.sample(cand, 10)
pick += [p for p in cand if p[1] in ("3840#6", "4860#2") or p[2] == "T11LP"]
lines = []
for n, F, rule in pick:
    P = R.primes_of(n)
    if rule == "S1":
        c = R.S1const(F); v = c * R.Pi(P)
        lines.append("n=%d F=%s S1: M=%s GP=%s Pi_P=%s product=%s ok=%s" % (n, F, R.minimal(R.LAM[F]), c, R.Pi(P), v, v <= 1))
    elif rule == "T6":
        lines.append("n=%d F=%s T6: (*)=%s primes(n)=%s ok=%s" % (n, F, R.star(F), P, R.star(F) and set(P) <= {2, 3, 5}))
    else:
        r = n // R.ORDER[F]
        Rv = C.crit(F, r)[0]
        lines.append("n=%d F=%s %s: r=%d (*)=%s Crit R=%s ok=%s (Theorem 10; no prime condition)" % (n, F, rule, r, R.star(F), Rv, Rv < 1))
print("\n".join(lines))
open(__import__("os").path.dirname(__import__("os").path.abspath(__file__)) + "/" + "spot.log", "w").write("seed 274\n" + "\n".join(lines) + "\n")
