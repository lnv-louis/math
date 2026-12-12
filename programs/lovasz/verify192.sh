#!/bin/sh
# Order 192: checks the theorem cuts, replays every Hamiltonian cycle word with check192.py,
# runs tamper tests, and re-runs the completeness check comp192.c on the listed generating sets.
# Usage (from any directory; needs python3 and a C compiler):
#   sh verify192.sh WORDS          WORDS = words192.enc.xz (release asset), or words192.txt / .gz / .xz (2,118,443 words, kept outside this folder)
#   sh verify192.sh --quick        everything except the full replay
#   GAP=/path/to/gap sh verify192.sh ...   also recomputes the cuts and binds the permutations to SmallGroup ids
# Uses 2 CPU cores: the replay and the completeness check run side by side (about 13 minutes).
set -e
case "$1" in
  --quick) WORDS= ;;
  "") echo "usage: sh verify192.sh WORDS | --quick"; exit 2 ;;
  /*) WORDS=$1 ;;
  *) WORDS=$(pwd)/$1 ;;
esac
cd "$(dirname "$0")"
ESHA=3eb7787896507e0bd5a1a2cb5ec5f2aa6a48386f18a56271babe2aceb9da0ec5   # words192.enc.xz (release asset)
TSHA=8759c634d6ccab2de25bbd031460770df15a950ffcd3f12926fe7ac90116d55c   # words192.txt.xz (same words, plain form)
case "$WORDS" in *.xz)
  got=$(shasum -a 256 "$WORDS" | cut -d' ' -f1)
  case "$WORDS" in *.enc.xz) want=$ESHA ;; *) want=$TSHA ;; esac
  [ "$got" = "$want" ] || { echo "FAIL: sha256 of $WORDS is $got, expected $want"; exit 1; }
  echo "$(basename "$WORDS") sha256 OK" ;;
esac
HERE=$(pwd)
W=$(mktemp -d "${TMPDIR:-/tmp}/v192.XXXXXX")
cleanup() { rm -f "$W"/*; rmdir "$W"; }
trap cleanup EXIT
dec_enc() { xz -dc "$1" | python3 -B decode192.py; }
fail() { echo "FAIL: $*"; exit 1; }
for f in permsub192 sets192 aut192 cuts192; do gzip -dc data/$f.txt.gz > "$W/$f.txt"; done

# 1. Theorem cuts: 1543 groups = 11 abelian + 120 kw + 126 m2p + 1286 residual, and the data covers
#    exactly the residual groups.
grep -v '^#' "$W/cuts192.txt" | awk '{c[$2]++; t++} END {print t, c["abelian"], c["kw"], c["m2p"], c["residual"]}' > "$W/cnt"
[ "$(cat "$W/cnt")" = "1543 11 120 126 1286" ] || fail "cut counts $(cat "$W/cnt")"
awk '$2=="residual"{print $1}' "$W/cuts192.txt" > "$W/ids"
awk '/^G /{print $2}' "$W/sets192.txt" | cmp -s - "$W/ids" || fail "set groups differ from residual"
awk '/^G /{print $2}' "$W/permsub192.txt" | cmp -s - "$W/ids" || fail "perm groups differ from residual"
awk '/^A /{print $2}' "$W/aut192.txt" | cmp -s - "$W/ids" || fail "aut groups differ from residual"
echo "cuts: 1543 groups = 11 abelian + 120 kw + 126 m2p + 1286 residual; data covers the residual ones"
if [ -n "$GAP" ]; then
  python3 -B mkgapperms.py "$W/permsub192.txt" "$W/perms.g"
  (cd "$W" && "$GAP" -q "$HERE/cut192.g") > "$W/gap.out"
  grep '^cut ' "$W/gap.out" | cut -d' ' -f2- > "$W/gapcuts"
  grep -v '^#' "$W/cuts192.txt" | cmp -s - "$W/gapcuts" || fail "GAP cuts differ from data/cuts192"
  grep -q '^PERMIDS 1286 bad 0 ids_equal_residual true' "$W/gap.out" || fail "IdGroup binding: $(grep PERMIDS "$W/gap.out")"
  echo "GAP: cuts recomputed and equal; IdGroup binds all 1286 permutation groups"
fi

# 2. Tamper tests on the four groups closed by SAT (181, 950, 953, 961): clean passes, each tamper fails.
awk '/^G /{on=($2==181||$2==950||$2==953||$2==961)} on' "$W/permsub192.txt" > "$W/p4.txt"
gzip -dc data/words192-sat.txt.gz > "$W/w.txt"
awk -F'|' '{split($1,h," "); printf "G %s\nS", h[2]; for(i=4;i<=length(h);i++) printf " %s", h[i]; print ""}' "$W/w.txt" > "$W/s4.txt"
python3 -B check192.py "$W/p4.txt" "$W/s4.txt" "$W/w.txt" > "$W/out" || { cat "$W/out"; fail "SAT words"; }
grep -q 'sets 4 ok 4 bad 0 duplicates 0 unlisted 0 missing 0' "$W/out" || fail "SAT words: $(cat "$W/out")"
awk 'NR==1{n=split($0,a,"|"); split(a[2],b," "); t=b[1]; b[1]=b[2]; b[2]=t; s=""; for(i=1;i<=length(b);i++) s=s" "b[i]; print a[1]"|"s; next} {print}' "$W/w.txt" > "$W/swap.txt"
sed '1d' "$W/w.txt" > "$W/drop.txt"
awk 'NR==1{sub(/ [0-9]+$/,"")} {print}' "$W/w.txt" > "$W/short.txt"
sed -n '1p' "$W/w.txt" | cat - "$W/w.txt" > "$W/dup.txt"
for t in swap drop short dup; do
  if python3 -B check192.py "$W/p4.txt" "$W/s4.txt" "$W/$t.txt" > /dev/null; then fail "tamper $t not caught"
  else echo "tamper $t caught"; fi
done

# 3. Completeness: comp192.c brute-forces every irredundant generating set of inverse classes in each
#    residual group and checks it lies in the Aut-orbit of exactly one listed set.
cc -O2 -o "$W/comp" comp192.c
# negative test: drop one listed set of group 3; the check must report BAD
awk '/^G /{on=($2==3)} on' "$W/sets192.txt" | sed '2d' > "$W/s3.txt"; echo 3 > "$W/id3"
"$W/comp" "$W/permsub192.txt" "$W/s3.txt" "$W/id3" "$W/aut192.txt" | grep -q '^R 3 BAD' || fail "dropped set not caught"
echo "completeness: dropped set caught"
"$W/comp" "$W/permsub192.txt" "$W/sets192.txt" "$W/ids" "$W/aut192.txt" > "$W/comp.log" &
CP=$!

# 4. Full replay of all 2,118,447 words: the external file plus the 4 SAT words.
if [ -n "$WORDS" ]; then
  case "$WORDS" in
    *.enc.xz) DEC=dec_enc ;; *.xz) DEC="xz -dc" ;; *.gz) DEC="gzip -dc" ;; *) DEC=cat ;;
  esac
  $DEC "$WORDS" | python3 -B check192.py "$W/permsub192.txt" "$W/sets192.txt" - data/words192-sat.txt.gz > "$W/replay.out" || true
  tail -1 "$W/replay.out"
  grep -q '^groups 1286 sets 2118447 ok 2118447 bad 0 duplicates 0 unlisted 0 missing 0$' "$W/replay.out" || { wait $CP; fail "replay"; }
fi

wait $CP
tail -1 "$W/comp.log"
[ "$(grep -c '^R [0-9]* OK ' "$W/comp.log")" = 1286 ] || fail "completeness: not 1286 groups OK"
grep -q '^END groups_bad=0 brute_total=1040829032$' "$W/comp.log" || fail "completeness END line"
echo "completeness: 1286 groups OK, 1,040,829,032 irredundant generating sets, all covered"
[ -n "$WORDS" ] && echo ALL OK || echo "QUICK OK (full replay skipped)"
