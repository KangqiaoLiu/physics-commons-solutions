#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for s in verify_all_lengths.py verify_ising.py verify_ising_rates.py verify_strong_field.py verify_xx_surrogate.py; do
  echo "Running $s"
  python3 -B "$s"
done
