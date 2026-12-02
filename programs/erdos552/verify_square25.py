from pathlib import Path
import sys

from pysat.solvers import Solver


def verify(model):
    _, _, edges, _, clauses = model(5)
    for start in range(0, 18, 3):
        a, b, c = range(start, start + 3)
        clauses.extend(([edges[a, b]], [-edges[a, c]], [-edges[b, c]]))
    for missing in ((), (2,), (2, 2), (2, 3), (2, 4)):
        cube = []
        for u in range(3):
            for g in range(2, 6):
                slot = [edges[u, v] for v in range(3*g, 3*g+3)]
                if u < len(missing) and missing[u] == g:
                    cube.extend([-e] for e in slot)
                else:
                    cube.append(slot)
        with Solver(name="cadical195", bootstrap_with=clauses + cube) as solver:
            assert solver.solve() is False
        print(f"N=25: missing slots {missing}: UNSAT.", flush=True)


if __name__ == "__main__":
    sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
    from enc_slots import model

    verify(model)
