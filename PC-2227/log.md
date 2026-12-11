# Reproduction and research log

The final theorem is in `proof.md`. The Ising estimates and XX comparison are in `supplement/`. The chronological research summary is in `trace/ai_trajectory.md`.

On 2026-12-11, the final preparation reran nine supplied scripts with Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0 and mpmath 1.3.0, with OPENBLAS_NUM_THREADS=1 and OMP_NUM_THREADS=1. All exited 0. Five scripts directly corresponding to the final proof and supplements are included with their actual output. Run `bash verification/run_all.sh` to reproduce them. Earlier-prime and composite-length diagnostics also passed; those superseded versions are not required for the final theorem.

The numerical checks are finite diagnostics. The rational independence, asymptotic estimates, and eigenbasis-independent count follow from the analytic proof. The official Ising checker was not run because a proof of its registered theorem has not been completed.
