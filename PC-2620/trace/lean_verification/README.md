# Redacted local Lean verification records

The following record and the adjacent logs were supplied by the formalization agent. Local absolute paths and the private session identifier have been replaced with placeholders. Reported raw log lengths refer to the original files before redaction. The original compile exit code is recorded in the supplied README; the fresh kernel and type checks have separate exit-code files. The wrapper is included as a record of the command environment, with path placeholders requiring substitution before reuse.

# PC-2620 Lean 4.35.0 Verification Logs Bundle

## Verified Source Identity (Unmodified)
- File: `submission/Solution.lean`
- Size: `168,766` UTF-8 bytes, `3,262` lines
- SHA-256: `895dcdb1093e2eaf6a8dc0277362afa31e75d33d89c5aa619d7c7f4c98ea7865`
- Identical across:
  1. `$GEMINI_WORKSPACE_DIR/pc2620_lean/Solution.lean`
  2. `My problem solutions/PC-2620_final_2026-12-08/submission/Solution.lean`
  3. `PC-2620_final_2026-12-08.zip -> PC-2620_final_2026-12-08/submission/Solution.lean`

## Toolchain & Dependency Versions
- Lean: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`
- Lake: `Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)`
- Mathlib git commit: `56a005855ea17e0b0958f73ec801ae140b0a1679`

## Commands Executed
1. Single-file compilation (original run, `2026-12-08 14:33`):
   - Command: `run_lean.sh -o Solution.olean Solution.lean` (wraps `lean -j 2 -R "$WORK"` with `LEAN_PATH` pointing to precompiled Mathlib `.olean`s)
   - Exit code: `0`
   - Raw log: `original_logs/Solution_build.log` (38,060 bytes; warnings only, zero errors)
2. Single-file compilation + `#print axioms higherOrderSkinDistillation` (original run, `2026-12-08 14:32`):
   - Exit code: `0`
   - Raw log: `original_logs/CheckSingleFile.log` (39,108 bytes; ends with `'higherOrderSkinDistillation' depends on axioms: [propext, Classical.choice, Quot.sound]`)
3. Independent kernel checker (`leanchecker Solution`):
   - Original raw log: `original_logs/leanchecker.log` (0 bytes, `EXIT=0`)
   - Fresh separated capture (`2026-12-08T07:01:25Z`): `fresh_capture/leanchecker_stdout.txt` (0 bytes), `fresh_capture/leanchecker_stderr.txt` (0 bytes), `fresh_capture/leanchecker_exit_code.txt` (`0`)
4. Theorem type check & axiom audit (`run_lean.sh TypeCheckAgainstChallenge.lean`):
   - Fresh separated capture (`2026-12-08T07:01:25Z`):
     - `fresh_capture/typecheck_axioms_stdout.txt`:
       `higherOrderSkinDistillation : ∃ M observedOrbital rx ry C q gap, M.DistillsCorner observedOrbital rx ry C q gap`
       `'higherOrderSkinDistillation' depends on axioms: [propext, Classical.choice, Quot.sound]`
     - `fresh_capture/typecheck_axioms_stderr.txt` (0 bytes)
     - `fresh_capture/typecheck_axioms_exit_code.txt` (`0`)

## Notes on Items 3 & 4
- **Local Gemini session record**: Accessing `$GEMINI_WORKSPACE_DIR/..` (`[GEMINI_SESSION]/`) returns `Operation not permitted` in the sandbox, so raw Gemini Desktop session transcripts/tool-call databases cannot be exported from inside this agent session.
- **Official `lake comparator` / Docker checker**: `/opt/lean-env` is absent on this macOS machine, `docker` is not installed on PATH, and the umbrella `Mathlib.olean` (required by `Challenge.lean`'s `import Mathlib`) is not built in `lean-tur-local`. Official V1 `lake comparator` certification is therefore deferred to the Physics Commons server.
