# PC-3072: Single-lift decomposition of local Hamiltonians in the AKLT scar algebras

For every positive interaction range $r$, every sufficiently long open spin-1 chain or even periodic spin-1 chain, and every Hermitian range-$r$ Hamiltonian $H$ in the lifted AKLT scar algebra, there exist a real $c$ and a Hermitian range-$r$ operator $K$ in the bond algebra such that $H=cS^z_{\rm tot}+K$. The proof uses the sufficient length bound $N=\max\{4,r,4(2r+1)(r+4)\}$ and allows spatially nonuniform interactions.

**Local original-checker verdict (2026-12-10):**

```json
{"valid": true, "level": "A", "milestone": "L4", "score": 1, "message": "accepted 1/1: ['aklt_single_lift']; time all:678s"}
```

## Materials

- [`submission/Solution.lean`](submission/Solution.lean): complete standalone Lean 4.35.0 proof of the registered theorem, as used in the checker run.
- [`proof/PROOF.md`](proof/PROOF.md): mathematical proof; [`proof/LEAN_PROOF_MAP.md`](proof/LEAN_PROOF_MAP.md): formal proof map. The argument establishes the full-chain bond algebra on the common kernel's orthogonal complement, classifies the kernel, and uses locality to force affine energies in all its weights.
- `source/`: modular Lean proof and independent exact-arithmetic regression programs.
- [`check_output.txt`](check_output.txt) and `verification/`: checker stdout/stderr/exit code, axiom audit, selected actual compiler and regression logs.
- [`log.md`](log.md) and [`trace/ai_trajectory.md`](trace/ai_trajectory.md): redacted research and collaboration records.
- [`references.bib`](references.bib): references.

## Reproduction

Obtain authorized access to the [official PC-3072 task](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks) (`tasks/PC-003072/`), and use its original `tests/README.md` and `environment/Dockerfile` to establish the pinned Lean 4.35.0 environment. Run the original verifier using the absolute path to this `submission/` directory, with the environment and invocation specified by the task. The original local invocation used `python3 -I check.py /absolute/path/to/submission` inside the authorized environment. The supplied standalone file is the checker input. Restricted task files are not distributed separately.

For independent exact arithmetic regression checks, install the Python dependencies from `verification/requirements.txt`, then run `bash verification/replay_exact.sh`. To assemble the standalone proof from the maintained modules, use `python3 verification/assemble_solution.py --challenge /authorized/path/Challenge.lean --source source --output /tmp/Solution.lean`.

## Sources

- [PC-3072 public problem statement](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3072).
- S. Moudgalya and O. I. Motrunich, *Exhaustive Characterization of Quantum Many-Body Scars Using Commutant Algebras*, Phys. Rev. X 14, 041069 (2024), [arXiv:2209.03377](https://arxiv.org/abs/2209.03377).
- N. O'Dea, L. Gioia, S. Moudgalya and O. I. Motrunich, *Locality forces equal energy spacing of quantum many-body scar towers*, [arXiv:2601.14206](https://arxiv.org/abs/2601.14206) (2026).
