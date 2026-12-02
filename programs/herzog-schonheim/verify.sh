#!/bin/sh
# Rerun both implementations (src/author, src/referee) on all 80 candidate orders, plus the
# certificates for 2880 and 4320, and compare them (src/check.py). Prints ALL OK on success.
# Usage: ./verify.sh            GAP=/path/to/gap ./verify.sh            JOBS=4 KEEP=1 ./verify.sh
# Needs: GAP 4 with the perfect-groups library (GAP's default install), python3 (stdlib only).
set -eu
cd "$(dirname "$0")"
GAP="${GAP:-gap}"
JOBS="${JOBS:-4}"
W=_run
rm -rf "$W"
mkdir -p "$W/author" "$W/referee"
T0=$(date +%s)
step() { echo "[$(( $(date +%s) - T0 ))s] $*"; }

step "GAP: simple orders <= 5000 and the 80 candidate orders (referee simple.g)"
(cd "$W" && "$GAP" -q -b ../src/referee/simple.g > simple.log 2>&1)
step "GAP: subgroup index sets of the perfect groups (author perfect_idx.g, referee perf.g)"
(cd "$W/author" && "$GAP" -q -b ../../src/author/perfect_idx.g > gap.log 2>&1)
(cd "$W/referee" && "$GAP" -q -b ../../src/referee/perf.g > gap.log 2>&1)

grep -vx -e 2880 -e 4320 data/orders.txt > "$W/orders78.txt"
step "R1: full divisor search, 78 orders + 2880, author profiles.py ($JOBS jobs)"
(echo 2880; cat "$W/orders78.txt") | xargs -P "$JOBS" -I{} sh -c 'python3 -B src/author/profiles.py {} 0 1000000 > '"$W"'/author/R1_{}.txt 2>&1'
step "R1: full divisor search, 78 orders, referee vprof.py ($JOBS jobs)"
xargs -P "$JOBS" -I{} sh -c 'python3 -B src/referee/vprof.py {} 1000000 > '"$W"'/referee/R1_{}.txt 2>&1' < "$W/orders78.txt"

step "R1 on the 3481 other orders in 1440..5000 (only solvable groups), both ($JOBS jobs)"
mkdir -p "$W/author/rest" "$W/referee/rest"
python3 -B -c 'c = set(map(int, open("data/orders.txt").read().split()))
print("\n".join(str(n) for n in range(1440, 5001) if n not in c))' > "$W/rest.txt"
xargs -P "$JOBS" -I{} sh -c 'python3 -B src/author/profiles.py {} 0 1000000 > '"$W"'/author/rest/{}.txt 2>&1' < "$W/rest.txt"
xargs -P "$JOBS" -I{} sh -c 'python3 -B src/referee/vprof.py {} 1000000 > '"$W"'/referee/rest/{}.txt 2>&1' < "$W/rest.txt"

step "R2: search restricted by the perfect residual F, six orders, both"
(cd "$W/author" && python3 -B ../../src/author/refine.py 1440 2160 2880 3240 4032 4320 > R2.txt)
(cd "$W/referee" && python3 -B ../../src/referee/vrefine.py 1440 2160 2880 3240 4032 4320 > R2.txt)

step "Fibre test at 2880 and 4320, both; certificates (cert4320.py)"
for k in "2880 60 1" "4320 60 1" "4320 120 1"; do
  tag=$(echo $k | tr ' ' _)
  (cd "$W/author" && python3 -B ../../src/author/residue.py $k > fibre_$tag.txt)
  (cd "$W/referee" && python3 -B ../../src/referee/vresidue.py $k > fibre_$tag.txt)
done
(cd "$W/referee" && python3 -B ../../src/referee/vresidue.py 2880 60 1 noSun > fibre_2880_60_1_noSun.txt)
(cd "$W/referee" && python3 -B ../../src/referee/cert4320.py > cert.txt)

step "Controls (n < 1440): Margolis-Schnabel order lists, both"
(cd "$W/author" && python3 -B ../../src/author/control_ms.py > control.txt)
(cd "$W/referee" && python3 -B ../../src/referee/control.py > control.txt)

step "Compare"
python3 -B src/check.py "$W"
step "done"
if [ "${KEEP:-0}" = 1 ]; then echo "outputs kept in $W/"; else rm -rf "$W"; fi
