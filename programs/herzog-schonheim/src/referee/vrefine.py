"""F-restricted profile search (referee). G nonsolvable, F = G^(oo) perfect, r = n/|F|.
Each subgroup index of G is h*l with h | r and l an index of a subgroup of F. Usage: python3 -B vrefine.py n..."""
import sys, time
import vprof as V
from perf_idx import IDX  # GAP output (perf.g), next to this file

def allowed(n, key):
    m = key[0]; r = n // m
    return {h * l for h in range(1, r + 1) if r % h == 0 for l in IDX[key] if h * l >= 3}

if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        for key in sorted(IDX):
            if n % key[0]: continue
            t = time.time()
            P = V.search(n, allowed(n, key))
            print(n, "F=", key, "r=", n // key[0], "profiles", len(P), "%.1fs" % (time.time() - t), flush=True)
            with open("refined_%d_%d_%d.txt" % (n, key[0], key[1]), "w") as f:
                for p in P: f.write(" ".join(map(str, p)) + "\n")
