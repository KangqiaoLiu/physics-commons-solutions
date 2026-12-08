# Dynamical distillation of corner skin modes in a loss-only Lindblad lattice

[Physics Commons PC-2620](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2620) · [Main proof](proof.md) · [Formal Lean 4 proof](submission/Solution.lean)

We construct a fixed two-orbital lattice on every open square of $N \times N$ cells ($N \ge 2$) and provide both a complete analytical proof (`proof.md`) and a complete, sorry-free Lean `v4.35.0` formalization (`submission/Solution.lean`) of the registered theorem `higherOrderSkinDistillation`.

For every $N \ge 2$, the $N$ boundary population modes are localized at the same corner ($C = 32$, $q = 1/2$, gauge constants $r_x = 1/2, r_y = 1$) and separated from all bulk population modes by a uniform population-rate gap exceeding $17/40$ (certifying the formal gap parameter $\mathrm{gap} = 1/5$). The slowest mode is unique, and the exact unconditioned corner occupation starting from a single excitation at that site satisfies
$$\lim_{t \to \infty} e^{\Gamma_* t} n_s(t) = \left[\frac{2 \sin^2(\pi/(N+1))}{(N+1) Z_N}\right]^2 > 0,$$
with $\Gamma_* = 9/8 - \cos(\pi/(N+1))/10$ and $Z_N = \sum_{l=0}^{N-1} 4^{-l}$. The model has a Hermitian parent Hamiltonian, fixed translated local loss templates, and full Lindblad recycling dynamics; the complete many-body Liouvillian spectrum is derived in Sec. 6 of `proof.md`.

A complementary construction, `uniform_filling_construction.md`, gives a uniform-in-size bound on the bulk contribution to the corner occupation from a fully occupied lattice.

## Reproduction

### Lean 4.35.0 formal proof verification

`submission/Solution.lean` (168,766 bytes, 3,262 lines) is a self-contained Lean `v4.35.0` proof against Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`). The local verification records document successful compilation with Lean v4.35.0, a fresh `leanchecker` exit code of 0, and a fresh theorem type check and axiom audit with exit code 0 and dependencies `[propext, Classical.choice, Quot.sound]`. The redacted original compiler logs and fresh captures are provided in [`trace/lean_verification/`](trace/lean_verification/README.md). The official comparator has not yet been executed in its prescribed environment. See `CHECKER_STATUS.md`, `check_output.txt`, and `trace/lean_verification/README.md`.

### Independent numerical checks

```sh
python -B verify_challenge_mirror.py
python -m pip install -r requirements.txt
python -B verify_registered_model.py
python -B verify.py
python -B verify_fock_spectrum.py
```

The standard-library script `verify_challenge_mirror.py` checks finite-size instances of the lattice, eigenbasis, localization, rates, and density trajectory for $N = 2, \dots, 6$ (`challenge_mirror_verification_output.txt`). `verify_registered_model.py` verifies the main construction for $N = 2, 3, 4, 5, 6, 8, 16, 32, 64$ (`registered_model_verification_output.txt`). The remaining two scripts reproduce the companion uniform-filling construction.

The work record is in `log.md`; `ai_trajectory.md` indexes the redacted research and formalization records in `trace/`. The draft issue is in `submission_draft.md`.
