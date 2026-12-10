#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../source"
for f in check_periodic_paths.py check_seam_cut.py check_representatives.py check_integer_mps.py check_energy_spacing.py check_open_chain.py check_virtual_raising.py check_official_extra_energy.py; do
  printf '\n== %s ==\n' "$f"
  python3 -B "$f"
done
