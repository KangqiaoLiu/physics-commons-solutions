# [PC-2100] Solution: A regularly connected nearest-neighbor architecture with sharp quadratic anticoncentration size

### Problem

[PC-2100: Logarithmic-depth anti-concentration of local random quantum circuits on 2D lattices and regularly connected architectures](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2100)

### Result

For an even ring of $n$ qudits of local dimension $q\ge2$, independently choosing one of the two nearest-neighbor perfect matchings at each layer with probability $1/2$ gives a 1-regularly connected architecture whose anticoncentration size is $s_{\rm AC}=\frac14\log_2(2q^2/(q^2+1))n^2+O(n)$. Writing $c_q=\frac12\log_2(2q^2/(q^2+1))$, its normalized mean collision probability at complete depth $d=c_qn+O(1)$ is $Z/Z_H=1+2^{c_qn-d}+o(1)$. This refutes Conjecture 1 of Dalzell, Hunter-Jones and Brandão for the general regularly connected architecture class.

### Claim

negative result

### Checker verdict

No verdict is claimed. The registered Lean milestone concerns deterministic two-dimensional brickwork. This counterexample addresses the general architecture assertion and is submitted for review of the written proof.

### Materials

https://github.com/KangqiaoLiu/physics-commons-solutions/tree/main/PC-2100

### AI trajectory

https://github.com/KangqiaoLiu/physics-commons-solutions/blob/main/PC-2100/ai_trajectory.md

### Sources used

- [Dalzell, Hunter-Jones and Brandão, PRX Quantum 3, 010333 (2022)](https://doi.org/10.1103/PRXQuantum.3.010333), Definition 5, Conjecture 1, Theorems 1, 3 and 9.
- [Heinrich, Haferkamp, Roth and Helsen, Phys. Rev. Lett. 137, 050601 (2026)](https://doi.org/10.1103/z3mp-5gml), [arXiv:2510.23719v2](https://arxiv.org/html/2510.23719v2), Theorem 1, used for the relative-error state-design consequence.
- [Physics Commons PC-2100](https://openrsi.foundation/openrsi-physics/#commons/p/PC-2100).

### Tools used

ChatGPT (GPT-6.2 Thinking) assisted with the construction, proof, literature search, Python verification and preparation of the materials. A separate AI review checked the proof against the cited theorems and independently reproduced the original verification results. The finite-size checks use Python standard-library Fraction arithmetic.

### Contributors

Kangqiao Liu | School of Science, Xihua University | 0000-0002-4014-5728 | KangqiaoLiu | solver

### Notes

The even-ring architecture uses independent Haar gates and independent fair matching choices, with exactly one gate per site in each complete layer. The architecture family is also defined for odd system sizes and for two sites. The regular connectivity bound holds for arbitrary observed gate prefixes, including incomplete layers. The proof includes a sharp crossover and an analytic lower bound that excludes incomplete circuits of subquadratic size. The deterministic two-dimensional sub-question remains open in this submission. Run `python3 verify.py` and `python3 verify_connectivity.py` to reproduce the exact finite-size and connectivity checks. The AI trajectory is a redacted chat-export excerpt, with selected progress updates summarized.

