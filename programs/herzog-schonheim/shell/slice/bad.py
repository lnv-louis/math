"""For r: (i) max over U not containing 1 of W(Sh(U,U,U))/pi(U) (an upper bound for every
bad triple with 1 not in U); (ii) slack W(Sh_full) - 1 and the forced indices d with 1/d > slack.
Usage: python3 -B bad.py r ..."""
from common import *
for r in map(int, sys.argv[1:]):
    best = (Fr(0), None)
    for U in upsets(r):
        if not U or 1 in U:
            continue
        q = W(shell(U, U, U)) / pi(r, U)
        if q > best[0]:
            best = (q, sorted(U)[:6])
    full = set(divisors(r))
    Wf = W(shell(set(), full, full))
    WfA = W(shell(full, set(), full))
    slack = Wf - 1
    forced = sorted(d for d in shell(set(), full, full) if Fr(1, d) > slack)
    print(r, "max_{1 notin U} W(Sh(U,U,U))/pi(U) =", float(best[0]), best[1],
          "| full B-config W =", Wf, float(Wf), "A-variant", float(WfA), "| forced d:", forced, flush=True)
