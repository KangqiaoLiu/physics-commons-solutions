#!/usr/bin/env bash
set -euo pipefail
# arguments: path to extracted Zhang source at 6f8d0c1, output dir
src=$(realpath "$1"); out="$2"; mkdir -p "$out"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 --version
for case in obstruction pulses homogeneous upper; do
  name=$case
  if [ "$name" = pulses ]; then name=pulse; fi
  timeout 240 python3 -I -B -c 'import sys,runpy;sys.path.insert(0,sys.argv.pop(1));runpy.run_path(sys.argv.pop(1),run_name="__main__")' "$src/scripts" "$src/scripts/verify_$case.py" > "$out/$name-check.txt"
  echo "$case: exit 0"
  diff -u --label reference --label rerun "$src/results/$name-check.txt" "$out/$name-check.txt" || test "$?" = 1 
done
