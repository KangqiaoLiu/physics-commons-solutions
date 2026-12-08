#!/usr/bin/env bash
set -e
WORK="$(cd "$(dirname "$0")" && pwd)"
PKGS="[LEAN_PROJECT]/.lake/packages"
LEAN="[ELAN_HOME]/toolchains/leanprover--lean4---v4.35.0/bin/lean"
LP="$WORK"
for d in "$PKGS"/*/.lake/build/lib/lean; do
  if [ -d "$d" ]; then LP="${LP}:$d"; fi
done
export LEAN_PATH="$LP"
cd "$WORK"
exec "$LEAN" -j 2 -R "$WORK" "$@"
