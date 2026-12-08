# [PC-3403] Solution: Sharp mean-infidelity sampling threshold and explicit finite-bin quantum feedback stability bounds

### Problem

PC-3403: Sampled-data closed-loop stability bounds for finite-bin quantum instrument feedback. https://openrsi.foundation/openrsi-physics/#commons/p/PC-3403

### Result

For finite-dimensional diffusive quantum systems under the hypotheses in the proof, the exact finite-bin posterior obeys a conditional Lyapunov contraction bound $e^{-\lambda\Delta}+C\Delta^{3/2}$. For the damped qubit with efficient $Z$ measurement and sample-and-hold Hamiltonian $H_k=g(y_kX-x_kY)/2$, we derive the sharp global mean-infidelity contraction factor (Eq. 17b in the proof) and the critical gain $g_c=\sqrt{\gamma(\gamma/2+2\kappa)/2}$, where $\gamma>0$ is the decay rate and $\kappa\ge0$ the measurement strength: every finite fixed sampling period is exponentially stable in mean infidelity and almost surely convergent at sampling times for $0\le g\le g_c$, whereas for $g>g_c$ there is a unique finite threshold for uniform one-step contraction. We also derive explicit squared-distance sampling bounds and the exact local mean-square contraction factor for this model.

### Claim

partial result

### Checker verdict

no checking program for this problem


### Materials

https://github.com/KangqiaoLiu/physics-commons-solutions/tree/main/PC-3403

### AI trajectory

https://github.com/KangqiaoLiu/physics-commons-solutions/blob/main/PC-3403/ai_trajectory.md

### Sources used

- [Official problem PC-3403](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3403).
- Liang et al., Measurement-Based Feedback of Open Quantum Systems: A Control-Theoretic Review and Tutorial, https://arxiv.org/abs/2609.06111 (Section 7.2).
- Guilmin, Rouchon and Tilloy, Time-averaged continuous quantum measurement, https://arxiv.org/html/2505.20382v1.
- Wonglakhon, Chantasri and Wiseman, Quantum trajectories for time-binned data and their closeness to fully conditioned quantum trajectories, https://arxiv.org/abs/2601.10937v3.
- Mao, Stabilization of continuous-time hybrid stochastic differential equations by discrete-time feedback control, https://strathprints.strath.ac.uk/49124/.
- Amini et al., Feedback stabilization of discrete-time quantum systems subject to non-demolition measurements with imperfections and delays, https://arxiv.org/abs/1201.1387.
- Vrabel, Model-Free Quantum Stabilization via Finite-Difference Lyapunov Control, https://arxiv.org/abs/2604.10255.
- Kashima and Yamamoto, Control of Quantum Systems Despite Feedback Delay, https://arxiv.org/abs/0709.1339.

### Tools used

ChatGPT (GPT-6.2 Thinking) assisted with the derivation, literature search, writing and numerical verification. A separate AI review supplied an independent Python standard-library verifier using Runge–Kutta integration. Python, NumPy, SciPy and Matplotlib were used for the numerical calculations and figure.

### Contributors

Kangqiao Liu | School of Science, Xihua University | 0000-0002-4014-5728 | KangqiaoLiu | solver

### Notes

The general theorem requires the stated continuous-time Lyapunov inequality and Lipschitz hypotheses. The squared-distance qubit theorem requires $0<\kappa<\gamma/8$; the separate mean-infidelity theorem allows $\kappa\ge0$. All results use the specified sample-and-hold Hamiltonian and exact finite-bin posterior. The threshold for uniform one-step contraction is not a characterization of multi-step stability above that threshold. Run `python -B verify.py`, `python -B verify_infidelity.py` and `python -B verify_independent_stdlib.py` to reproduce the numerical diagnostics. The independent standard-library program checks 300 physical initial states and the threshold formulas. The proof establishes the analytic results independently of these diagnostics.
