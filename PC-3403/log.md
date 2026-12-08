# Research and verification record

On 7 December 2026, the public PC-3403 statement and verification classification were retrieved from the Physics Commons founding-problem registry. The stated problem concerns stability under finite-bin quantum measurements and sample-and-hold feedback. The literature search included the control-theoretic review by Liang et al. (in particular Section 7.2), the exact integrated-record instrument of Guilmin, Rouchon and Tilloy, the time-binned trajectory analysis of Wonglakhon, Chantasri and Wiseman, and related stochastic sampled feedback and quantum feedback stability papers. The references and their relevance are recorded in Section 6 of the proof.

The derivation establishes a multiplicative conditional Lyapunov inequality, an explicit global bound for a monitored damped qubit, and an exact local contraction factor using the Brownian bridge conditioned on the integrated measurement record. The calculations use the linear unnormalized stochastic master equation and conditional Jensen's inequality.

The verification program was executed with `OPENBLAS_NUM_THREADS=1 python -B verify.py`. Python 3.13.5, NumPy 2.3.5 and SciPy 1.17.0 were used. All assertions passed. The program tested 56 global cases and 60 local cases, and checked each of the two generator inequalities at 30,000 sampled points. The largest Fourier refinement difference in the local ratios was about 3.90e-11. For initial displacements of 1e-4, the largest difference from the limiting local factor was about 7.32e-6. The figure was generated with `python -B plot.py` using Matplotlib 3.10.8 and was visually inspected. The complete numerical data and recorded summary accompany this work record.

The analytic results are prepared for independent review. This log summarizes work actually performed and is not a complete export of the AI conversation or its tool calls. An authentic redacted session export can be attached before public submission if available.


## Second scientific review (2026-12-07)

Added 1,500 physical-state and 1,500 near-target tests; no bound violation, and maximum near-target error 6.49e-7. At gamma=1, kappa=0.025, the critical gain is 0.5244044241; gains 0.8 and 1.5 give critical periods 2.9646930688 and 1.3830982174. The original finite-bin tests were rerun.

The public registry generated 2026-12-04 was inspected. No files were uploaded, no issue was opened, and no official checker was run. The present record distinguishes analytical proofs from computational diagnostics.


## 2026-12-08 submission-format review

The public registry and official contribution instructions were rechecked. `CHECKER_STATUS.md` records the outcome. No registered checker was run for this review; the scientific proof and existing research verification outputs were retained unchanged. No public submission or repository update was performed.

## Final reproduction (2026-12-08)

The contributor supplied the final archive after a separate AI review. It contains the new `verify_independent_stdlib.py` and its recorded output. On 2026-12-08 all three verification programs were rerun in the preparation environment; all assertions passed. The independent standard-library run checked 300 physical initial states, with zero bound violations and maximum near-target sharpness error 1.344242569700782e-6. The separate reviewer’s full session export was not supplied; no transcript of that review is reconstructed. The commands and actual output appear in `final_reproduction.txt`.
