#!/bin/sh
# Solve and DRAT-check every F10 cube: check_half_frequency_cubes.sh DIR [JOBS]
set -e
dir=$1
jobs=${2:-4}
ls "$dir"/c*.cnf | xargs -P "$jobs" -I{} sh -c '
  kissat -q {} {}.drat > {}.out || [ $? -eq 20 ]
  grep -qx "s UNSATISFIABLE" {}.out
  drat-trim {} {}.drat > {}.check
  grep -q "s VERIFIED" {}.check && rm {}.drat && echo "{} verified"
'
