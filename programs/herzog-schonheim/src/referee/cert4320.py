"""Arithmetic facts used in the hand certificates for 2880 (F=A5) and 4320 (F=A5, SL(2,5))."""
from perf_idx import IDX  # GAP output (perf.g), next to this file
def cov(r, hs): return sum(1 for x in range(r) if any(x % h == 0 for h in hs))
def opts(d, r, key):
    o = ["U"] if r % d == 0 else []
    return o + [(l, d // l) for l in IDX[key] if l > 1 and d % l == 0 and r % (d // l) == 0]
for n, key, ds in [(2880, (60, 1), [4, 6, 8, 12, 16, 18]), (4320, (60, 1), [3, 6, 9, 12, 18, 24, 36, 45, 48, 54, 72]),
                   (4320, (120, 1), [3, 6, 9, 12, 18, 24, 36, 45, 54])]:
    r = n // key[0]
    print(n, key, "r", r, {d: opts(d, r, key) for d in ds})
print("Z72: |4Z u 9Z| =", cov(72, [4, 9]), " |8Z u 9Z| =", cov(72, [8, 9]), "  Z36: |4Z u 9Z| =", cov(36, [4, 9]))
