#!/usr/bin/env bash
# Local compile and axiom audit, not the official checker.
set -euo pipefail
if [[ $# -ne 2 ]]; then
  echo "usage: $0 /authorized/path/Challenge.lean /private/output/directory" >&2
  exit 2
fi
root="$(cd "$(dirname "$0")" && pwd)"
challenge="$1"
out="$2"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
umask 077
python3 "$root/assemble_solution.py" --challenge "$challenge" --output "$out/Solution.lean"
cd "$out"
export LEAN_PATH="$PWD:$(printenv LEAN_PATH || true)"
lean --version
lean -j 1 -o Solution.olean Solution.lean
printf 'import Solution\n#print axioms rhombus_disorder_amoeba\n' > Audit.lean
lean -j 1 Audit.lean
