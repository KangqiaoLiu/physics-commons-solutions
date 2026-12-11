# PC-2227: Exponential effective dimension and atypical-state bounds in a fixed two-orbital quench

[Physics Commons problem PC-2227](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2227) · Kangqiao Liu, School of Science, Xihua University

**Claim: partial result.** For every sufficiently large integer $L$, a fixed nearest-neighbor two-orbital spin chain and a specified cell-product initial state yield, in the full half-filled zero-cell-momentum sector and shell $|E|\le L^{2/3}$, retained weight $W\to1$, $D_{\rm eff}=2^LW$, and $\log D(L)=L\log4+O(\log L)$. For a fixed norm-one cell observable at accuracy $1/4$, the atypical-eigenvector fraction in every energy eigenbasis is bounded by $2\,4^L e^{-2LI(25/28)}/D(L)$, where $2I(25/28)>0.96849$. Atypical states exist in the shell. Thus the comparison holds with $\eta=0.75$ and $a=0.90$ per cell (or $0.375$ and $0.45$ per spin site). The model maps to free fermions. No extra conserved-charge restriction or special chain-length sequence is imposed.

For the registered tilted-field Ising chain, we prove a strong-field magnetization bound $\|P_E M P_E\|\le3/g$, absence of atypical eigenvectors for $g=32$ at the prescribed accuracy, and $D_{\rm eff}=\Omega(\sqrt V)$ for any fixed $g>0$ at longitudinal field $-1$. An exponential effective-dimension lower bound for the registered model remains open. The official checker has not been run.

## Materials

- `proof.md`: complete analytic proof of the all-length construction, including spin realization and treatment of distinct energy projectors.
- `supplement/ising_partial.md`, `supplement/strong_field.md`, `supplement/xx_average.md`: partial Ising results and the rotation-averaged comparison.
- `references.md`: related literature and scope.
- `verification/`: five reproducible finite checks and recorded outputs.
- `check_output.txt`: official checker status and independent verification status.
- `log.md`, `trace/ai_trajectory.md`: research and verification record.

## Reproduce

```sh
python3 -m pip install -r requirements.txt
bash verification/run_all.sh
```

Python 3.13.5 was used for the final rerun. The proof is analytic; the finite tests do not certify the infinite-size theorem or the official Lean milestone.
