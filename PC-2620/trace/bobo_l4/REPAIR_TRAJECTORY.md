# Repair trajectory

1. Read the supplied handoff instructions and preserved the original submitted source.
2. Compared all 19 official input files with the previously retrieved official task package. They matched byte for byte before running the verifier.
3. Compared the candidate with the submitted source. Its only change is replacing the twelve selective Mathlib imports at the top by the challenge's `import Mathlib`. The byte sequence after the imports is identical.
4. Verified the Linux Lean 4.35.0 release archive against the SHA-256 in the official Dockerfile. Checked out the official Physlib revision and verified every Git dependency against the challenge's manifest. Downloaded the Mathlib cache and replayed the Dockerfile's Mathlib build targets to normalize cache metadata.
5. Used an outer Linux network namespace and read-only mount of the dependency tree at `/opt/lean-env`. This environment is not the remote Judge; the unmodified official adapter reported its documented native fallback when nested bubblewrap could not initialize networking. The outer namespace had no network routes.
6. Ran the official Python checker and the exact Lake comparator configuration in separate clean projects. See the captured stdout/stderr and exit codes for what each run established.

The pre-repair analytical and formalization records in this directory are preserved as supplied. Their statements about verification describe that earlier stage. The top-level README and the new verifier captures are the records for this run.

## Diagnosis after the import-only candidate

The import-only candidate failed to compile because the full import introduced an ambiguity between `_root_.gauge` and the project's `Lattice.gauge`. The repair qualifies the existing `unfold` argument. The checked proof is otherwise preserved.

For the type-level investigation, the original and repaired copies of the definition block were each analyzed in separate Lean files. The registered copy was printed from the compiled `Challenge` module. All three used `set_option pp.all true in #print PC002620.Modes.VisibleInDensity` (option scope shown on two lines in the diagnostic input). The first diagnostic generation produced an unmatched section terminator; its trace is retained as `10a`, and the corrected clean printouts are `10_*`. The elaboration diffs show the normed structure instance choice rather than a change to the physics statement.
