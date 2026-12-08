# [PC-2620] Solution: A corner-localized decay branch with a unique slowest mode in an open Lindblad lattice

### Problem

PC-2620 — Dynamical distillation of higher-order skin and boundary modes in the full Lindblad master-equation framework. https://openrsi.foundation/openrsi-physics/#commons/p/PC-2620

### Result

For every square sample of $N\ge 2$ cells along each direction, a fixed two-orbital Hermitian Hamiltonian and translated local loss templates produce exactly $N$ corner-localized boundary population modes and a unique slowest mode, with a uniform gap greater than $17/40$ between the boundary and bulk population rates. Starting with one excitation at the corner, $e^{\Gamma_* t} n_s(t)$ converges to $[2\sin^2(\pi/(N+1))/((N+1)Z_N)]^2 > 0$, where $\Gamma_* = 9/8 - \cos(\pi/(N+1))/10$ and $Z_N = \sum_{l=0}^{N-1} 4^{-l}$. We provide both the complete analytical proof (`proof.md`, including the full many-body Liouvillian spectrum) and a complete, sorry-free Lean `v4.35.0` formal proof (`submission/Solution.lean`, 168,279 bytes, 3,251 lines) of the registered theorem `higherOrderSkinDistillation` with witnesses $(r_x, r_y, C, q, \mathrm{gap}) = (1/2, 1, 32, 1/2, 1/5)$.

### Claim

full solution

### Checker verdict

```json
{"valid": true, "level": "A", "milestone": "L4", "score": 1, "message": "accepted 1/1: ['higherOrderSkinDistillation']; time all:725s"}
```

The unchanged official checker returned this verdict locally. The independent Lake comparator accepted the proof. Both returned exit code 0. The raw outputs and reproduction details are in `trace/bobo_l4/`. Official server re-verification on Issue #334 is pending.

### Materials

https://github.com/KangqiaoLiu/physics-commons-solutions/tree/main/PC-2620

### Sources used

- [Official problem PC-2620](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2620).
- F. Yang and E. J. Bergholtz, *Anatomy of higher-order non-Hermitian skin and boundary modes*, Phys. Rev. Research 7, 023233 (2025), especially Sec. VI. https://arxiv.org/html/2405.03750v3.
- F. Yang, M. Zelenayova, P. Molignini and E. J. Bergholtz, *Quantum dynamical signatures of non-Hermitian boundary modes*, arXiv:2506.16308v2 (2026), especially Secs. II–IV and VI. https://arxiv.org/abs/2506.16308.
- R. Sarkar, S. S. Hegde, A. Narayan and T. Meng, *Chiral damping with persistent edge states from the interplay of topologies in open quantum systems*, Commun. Phys. 9, 109 (2026), especially the Conclusions. https://doi.org/10.1038/s42005-026-02573-z.

### Tools used

ChatGPT (GPT-6.2 Thinking) assisted with the derivation, literature search, numerical verification and preparation of the proof. Gemini (Neon) carried out the Lean 4.35.0 formalization and local compilation and kernel verification. BoBo (ChatGPT Dot) carried out the pinned-environment comparator diagnosis and re-verification. Python, NumPy and SciPy were used for independent numerical checks. Rational arithmetic was used to check the exact parameter choices and constants.

### AI trajectory

https://github.com/KangqiaoLiu/physics-commons-solutions/blob/main/PC-2620/ai_trajectory.md

The index links the redacted conversation exports and original Lean logs. The complete Gemini Desktop tool-call database could not be exported due to local permissions.

### Contributors

Kangqiao Liu | School of Science, Xihua University | 0000-0002-4014-5728 | KangqiaoLiu | solver

### Notes

The same finite-range Hamiltonian and loss templates, including truncated jump supports, apply for all N >= 2. The gauge constants are 1/2 and 1, the localization constants are 32 and 1/2, and the formal gap parameter is 1/5. The mathematical correspondence to the registered theorem is detailed in `FORMALIZATION.md`. The target occupation prefactor is positive at every finite sample size and scales as $N^{-6}$. The time scale for separating the target within the boundary branch grows as $N^2$. Run `python -B verify_registered_model.py` for independent checks of the main model. The companion uniform-filling construction is documented separately. The official Lean task files are not redistributed.
