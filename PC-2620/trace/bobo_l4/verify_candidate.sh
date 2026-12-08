#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
handoff="$PWD/PC-2620_BoBo_handoff"
kind=${1:-candidate}
case "$kind" in
candidate) target="$handoff/candidate_import_mathlib/submission";;
baseline) target="$handoff/submitted_materials/submission";;
repaired) target="$PWD/repaired/submission";;
*) exit 2;;
esac
checker="$handoff/official_task/tests/verifier/check.py"
mode=${2:-official}
case "$mode" in
official)
  set -x
  bash run_in_mount.sh /usr/bin/python3 -I "$checker" "$target"
  ;;
raw)
  work=$(mktemp -d "$PWD/comparator-work/$kind.XXXXXXX")
  cp "${checker%/*}"/lean/{Challenge.lean,lakefile.toml,lake-manifest.json,lean-toolchain} "$work/"
  cp "$target/Solution.lean" "$work/"
  printf '%s\n' '{"challenge_module":"Challenge","solution_module":"Solution","theorem_names":["higherOrderSkinDistillation"],"permitted_axioms":["propext","Quot.sound","Classical.choice"]}' > "$work/comparator_all.json"
  set -x
  bash run_in_mount.sh /bin/bash -c 'cd "$1"; exec /usr/bin/env -i PATH=/opt/lean-env/elan/toolchains/leanprover--lean4---v4.35.0/bin:/opt/lean-env/bin:/usr/bin:/bin HOME="$1" TMPDIR="$1" ELAN_HOME=/opt/lean-env/elan LANG=C.UTF-8 LC_ALL=C.UTF-8 lake comparator "--config=$1/comparator_all.json"' bash "$work"
  ;;
*) exit 2;;
esac
