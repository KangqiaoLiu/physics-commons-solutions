# PC-5156 · reproduction

The independent check of the branch-cut singularity uses Python 3.12 and mpmath only. To reproduce that calculation and the submitted four Python checks, start from this directory with a disposable Python environment on Linux (bash, GNU timeout, diff, realpath). The versions used are in reproduce/requirements.txt.

    python3 -m pip install -r reproduce/requirements.txt
    python3 -I -B reproduce/endpoint.py
    python3 -I -B reproduce/recover.py ./pinned_source
    bash reproduce/replay.sh ./pinned_source ./rerun

The recovery script downloads the [public commit](https://github.com/wildfew/pc5156-floquet/tree/6f8d0c160cb65bc40c02903edf6c07f179f66dcd) and restores only the 23 selected public source files whose SHA-256 values it validates. Inspect the recovered scripts before replay. It does not run downloaded code. If network access is unavailable, download the same source archive separately and use its extracted root in place of ./pinned_source. The review did not redistribute the source archive, a gated task or the checker.

See reproduce/observed/ for the actual outputs. The two rational/decimal files matched byte for byte; replay_diff.txt records floating-point residual differences in the other two. The largest homogeneous exponentiation error was 2.10e−14. replay.sh reports differences rather than treating every nonidentical printed digit as a failure. The 95-digit comparison at the endpoint is a separate illustrative calculation. Analytic proofs in REVIEW.md carry the claims about all sizes and all branches. No independent Lean compilation is asserted.
