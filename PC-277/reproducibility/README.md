# Reproducibility Package — PC-277

This directory contains the standalone exact-arithmetic verification scripts accompanying the manuscript:

> **Optimality and rigidity for the Collins–Gisin–Linden–Massar–Popescu inequality with arbitrary measurements on maximally entangled states**
> Kangqiao Liu

## Contents

| File | Role |
| :--- | :--- |
| `verify_scalar_certificate.py` | Standalone exact rational arithmetic script verifying the complete Appendix A scalar certificate: the 10-term Bernoulli/$\pi$ coefficient enclosures, the exact truncation budget $45400712033 / 207360000000000 < 9/40000$, all 496 finite pairs $(d,h)$ for $2 \le d \le 32$, and all 400 bivariate Bernstein inequalities for $d \ge 33$. |
| `independent_verify_all.py` | Symbolic and numerical cross-checks of selected identities and cases: CGLMP score equivalence and outcome shifts, general-$n$ isometric Fourier encoding and score/nonprojectivity identities, three-eigenspace matrix pinching and strip bound, varying-support circulation bound and all eight Cauchy–Schwarz estimates, direct integral cross-checks of the scalar certificate, and quantitative nonprojectivity scaling probes. |

## Dependencies

- **Python**: 3.10+
- For `verify_scalar_certificate.py`: Python standard library (`fractions`, `math`) + `sympy`
- For `independent_verify_all.py`: Python standard library + `sympy`, `numpy`, `scipy`

## Running the Verification

```bash
python3 verify_scalar_certificate.py
python3 independent_verify_all.py
```

Expected final summary lines:
- `verify_scalar_certificate.py`:
  - `Truncation budget: 45400712033/207360000000000 (0.000218946335) < 9/40000 (0.000225000000)`
  - `Finite exact rational checks passed: 496 pairs (d=2..32).`
  - `Bernstein exact rational checks passed: 400 inequalities; ratio n_ij / (10^12 u_i) in [-0.007177142, 0.030207774] contained in [-0.009, 0.031].`
  - `PASS: Complete exact rational scalar certificate verified.`
- `independent_verify_all.py`:
  - `ALL INDEPENDENT CHECKS PASSED.`

## Scope and Companion Lean 4 Formalization

- **Analytical proofs**: Theorems 1–3, Corollary 1, and all supporting propositions and lemmas are proved analytically in the manuscript; `verify_scalar_certificate.py` performs the finite exact rational arithmetic checks documented in Appendix A, while `independent_verify_all.py` provides independent numerical and symbolic sanity checks (not a replacement for the analytical proofs).
- **Lean 4 formalization (Corollary 1 only)**: Both assertions of Corollary 1 ($n = d \ge 3$ optimality and rank-one rigidity on $|\Phi_d\rangle$) are additionally machine-checked in Lean 4.35.0 (`PC000277.cglmp_fourier_optimal` and `PC000277.cglmp_fourier_rigid`) and archived publicly at:
  `https://github.com/KangqiaoLiu/physics-commons-solutions/tree/fb788da20f8d979efd40ecae4f66c3d8eea8020b/PC-277` (Physics Commons issue `#1248`).
- **Upstream Attribution & License**: The Lean 4 formalization of the projective baseline builds on the upstream Apache-2.0 projective Lean development by Physical Superintelligence PBC (`https://github.com/physical-superintelligence/oqp-batch-2026/tree/e5dd29ca987a15c883f3a19a97372acf155b617c/oqp27-cglmp-inequalities/lean`), whose license and attribution are preserved in full.
