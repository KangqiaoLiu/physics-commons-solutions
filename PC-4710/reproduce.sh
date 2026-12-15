#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 PYTHONNOUSERSITE=1
unset PYTHONPATH PYTHONOPTIMIZE
for item in stacking_replay.py charges.py surface_bounds.py surface_replay.py; do
    printf '%s\n' "python3 -I -B -u code/$item"
    python3 -I -B -u "code/$item"
done
