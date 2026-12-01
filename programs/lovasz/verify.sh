#!/bin/sh
# Replays the order-144 and order-162 Hamiltonian cycle words with two independent checkers,
# runs tamper tests, and (with --full) re-runs the completeness check of the generating sets.
# Usage: sh verify.sh [--full]   (from this directory; needs python3 and, for --full, a C compiler)
set -e
cd "$(dirname "$0")"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
for N in 144 162; do
  python3 -B replay.py data/perm$N.txt.gz data/sets$N.txt.gz data/words$N.txt.gz
  python3 -B check.py $N data
done
# Tamper tests: each must fail.
gzip -dc data/words162.txt.gz > "$W/w.txt"
awk 'NR==1{n=split($0,a,"|"); split(a[2],b," "); t=b[1]; b[1]=b[2]; b[2]=t; s=""; for(i=1;i<=length(b);i++) s=s" "b[i]; print a[1]"|"s; next} {print}' "$W/w.txt" > "$W/swap.txt"
sed '1d' "$W/w.txt" > "$W/drop.txt"
awk 'NR==1{sub(/ [0-9]+$/,"")} {print}' "$W/w.txt" > "$W/short.txt"
sed -n '1p' "$W/w.txt" | cat - "$W/w.txt" > "$W/dup.txt"
for t in swap drop short dup; do
  if python3 -B replay.py data/perm162.txt.gz data/sets162.txt.gz "$W/$t.txt" > /dev/null; then
    echo "TAMPER $t NOT CAUGHT"; exit 1
  else echo "tamper $t caught"; fi
done
if [ "$1" = "--full" ]; then
  for f in perm144 perm162 aut144 aut162 sets144 sets162; do gzip -dc data/$f.txt.gz > "$W/$f.txt"; done
  cc -O2 -o "$W/enumv" enumv.c
  "$W/enumv" "$W/perm144.txt" "$W/aut144.txt" "$W/sets144.txt"
  ids=$(awk '/^G /{if($2!=54) printf "%s ", $2}' "$W/sets162.txt")
  "$W/enumv" "$W/perm162.txt" "$W/aut162.txt" "$W/sets162.txt" $ids
  "$W/enumv" "$W/perm162.txt" "$W/aut162.txt" "$W/sets162.txt" -54
fi
echo ALL OK
