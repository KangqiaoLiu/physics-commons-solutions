# Reproduction

Use the original private handoff on Linux amd64. The official files themselves are intentionally absent from this return ZIP. Do not redistribute the official task.

For a host with the original handoff's official Docker build and wrapper:

```bash
# Run from the original private handoff directory.
mkdir -p repaired/submission
cp /path/to/this-package/submission/Solution.lean repaired/submission/
docker build --platform linux/amd64 -t pc2620-lean-official:local official_task/environment
bash run_checker.sh docker repaired
```

This validation used the original checker entry point, `python3 -I .../official_task/tests/verifier/check.py .../submission`, in a locally mounted pinned Linux environment. It ran from a fresh checker temp directory. The separate diagnostic capture invoked the exact `lake comparator --config=.../comparator_all.json` from another fresh project. The execution scripts and captured outputs document these two local routes. Paths in some diagnostic logs are redacted as `[WORK]`; the result JSON, process exit codes and proof source are unmodified.
