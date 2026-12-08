#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
exec /usr/bin/unshare --user --map-current-user --net -- /usr/bin/bwrap --unshare-user --unshare-pid --die-with-parent \
  --ro-bind / / --dev /dev --proc /proc --tmpfs /home --tmpfs /opt \
  --ro-bind "$root/lean-env" /opt/lean-env \
  --bind "$root/judge-tmp" "$root/judge-tmp" \
  --bind "$root/comparator-work" "$root/comparator-work" \
  --setenv TMPDIR "$root/judge-tmp" --setenv HOME "$root/judge-tmp" \
  --chdir "$root" -- "$@"
