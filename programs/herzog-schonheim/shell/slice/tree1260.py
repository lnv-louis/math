"""Complete case tree for r = 1260 (P = Sylow-7 is normal in every solvable Q of order 1260).
Cases on the h = 7 local pairs (10,7), (12,7), (15,7); each case: SC fixpoint + PSC rule + Theorem 13 bound."""
import subprocess, sys
cases = [("12", "1/4", []), ("10", "1/4", []), ("15", "1/4", ["10", "12"]), ("15", "3/10", ["10", "12"])]
for l0, t, X in [("10", "1/4", []), ("12", "1/4", ["10"]), ("15", "3/10", ["10", "12"])]:
    out = subprocess.run([sys.executable, "-B", "psc.py", "1260", "7", l0, t] + X, capture_output=True, text=True).stdout
    print(out, end="", flush=True)
