# Explicit stability bounds for quantum feedback with finite sampling intervals

[Physics Commons PC-3403](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3403)

## Results

For finite-dimensional diffusive quantum systems with drift feedback, a fixed absorbing target, and a convex Lyapunov function with quadratic bounds, we derive an explicit sufficient sampling period that preserves exponential convergence under the exact finite-bin quantum instrument. The guaranteed rate decreases from the nominal continuous-time rate by at most a constant times the square root of the sampling period. For a qubit with continuous $Z$ measurement, spontaneous decay, and Hamiltonian feedback, a stronger global estimate gives a closed-form sufficient sampling period and a rate bound with a linear dependence on the sampling period. We also calculate the exact limiting one-step mean-square contraction factor near the target and identify an explicit gain-dependent sampling period above which one-step contraction fails.

The mathematical results and their assumptions are stated and proved in [proof.md](proof.md). The global sampling bounds refer to the exact Bayesian conditional state at the sampling times. The local obstruction concerns one-step contraction of the squared Bloch-vector distance, and the proof does not establish the long-time stability threshold beyond the certified interval. The public problem registry specifies expert review. This is a partial result for the feedback and measurement classes described in the proof.

## Reproduction

Use Python 3.13.5 with the package versions in `requirements.txt`. From this directory run:

```sh
python -m pip install -r requirements.txt
python -B verify.py
python -B plot.py
```

The first program evaluates the exact finite-bin instrument by Fourier inversion for 56 combinations of initial state, gain and sampling duration. It checks the nominal Lyapunov inequality and the held-control generator bound at 30,000 sampled points each. It also compares the local contraction formula with Fourier inversion for 60 small initial displacements, using two Fourier resolutions and two quadrature resolutions. The results are saved in `verification.json`, and the recorded summary is in `verification_output.txt`. The second program reproduces Figure 1 in the proof. The numerical calculations are floating-point diagnostics of the analytic results.

The literature used is listed in Section 6 of the proof. The separate work record is in `log.md`. The file `submission_draft.md` contains the draft issue text for author review before publication.


## Sharp mean-infidelity sampling threshold

For the held qubit feedback Hamiltonian, Section 4.3 establishes the exact global worst-case conditional mean-infidelity factor $q_J(\Delta)=e^{-\gamma\Delta}+2[B(\Delta)]_+$, with $B$ defined explicitly there. If $g\le\sqrt{(\gamma/2+2\kappa)\gamma/2}$, every finite fixed sampling period gives exponential convergence in mean infidelity and almost-sure convergence at sampling times. Above this gain there is a unique positive threshold for uniform one-step contraction, given by a scalar monotone equation. The result requires no upper bound on measurement-induced dephasing and uses the exact conditional state. It does not characterize multi-step stability above that threshold.

Run `python -B verify_infidelity.py` to reproduce the associated checks; the recorded output is in `infidelity_verification_output.txt`. The redacted prior conversation excerpts are in `ai_trajectory.md` and the present audit is documented in `log.md`.

## Official verification

See [CHECKER_STATUS.md](CHECKER_STATUS.md) for the registered checker status, scope of the contribution and independent reproduction outputs.

## Independent reproduction

`python -B verify_independent_stdlib.py` uses only the Python standard library and independently integrates the held-control equations and checks the scalar threshold equations. The recorded result is in `independent_stdlib_verification_output.txt`. All three verification programs were also rerun on 2026-12-08; see `final_reproduction.txt`.
