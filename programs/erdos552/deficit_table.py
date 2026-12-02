import csv
from math import isqrt, sqrt
import sys

# Boza v2 tables, cross-checked against Dynamic Survey Table IVa through 41.
# A tuple is (lower, upper); a scalar is a reported equality.
VALUES = (
    4, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
    (46, 47), 47, 49, (49, 50), 51, (51, 52), 53, (53, 54), 55, 56, 57, 58,
    (59, 60), (60, 61), (61, 62), (62, 63), 64, (64, 65), 66, 67, 68, 69,
    70, 71, 72, 73, 74, 75, 76, 77, (78, 79), 79, (80, 81), (81, 82),
    83, 84, 85, 86, 87, 88, 89, 90, 91, 92,
)
PUBLIC_CERTIFICATE_REPORTS = {39: 46, 51: 59}
SOURCE_PROOF_NOT_TRACED = {67, 73, 74, 76}


def main():
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("leaves", "R_lower", "R_upper", "D_lower", "D_upper",
                     "status", "external_R"))
    assert len(VALUES) == 82
    exact_deficits = []
    for n, value in enumerate(VALUES, start=1):
        lo, hi = value if isinstance(value, tuple) else (value, value)
        assert lo <= hi <= n + isqrt(n - 1) + 2 or n == 1, (n, lo, hi)
        external = PUBLIC_CERTIFICATE_REPORTS.get(n)
        if external is not None:
            assert lo <= external <= hi
        lo_deficit, hi_deficit = lo - n - sqrt(n), hi - n - sqrt(n)
        status = (
            "source reported; proof not traced" if n in SOURCE_PROOF_NOT_TRACED else
            "literature interval" if lo != hi else
            "independent SAT and literature" if n <= 8 else
            "literature exact"
        )
        if lo == hi and n not in SOURCE_PROOF_NOT_TRACED:
            exact_deficits.append((lo_deficit, n))
        writer.writerow((n, lo, hi, f"{lo_deficit:.6f}", f"{hi_deficit:.6f}",
                         status, external))
    deficit, n = min(exact_deficits)
    print(f"{len(VALUES)} rows; {len(exact_deficits)} exact without flagged provenance;"
          f" minimum exact R-n-sqrt(n) = {deficit:.6f} (n={n})", file=sys.stderr)


if __name__ == "__main__":
    main()
