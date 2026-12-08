# [PC-7037] Solution: Exponential clustering does not imply locality of boundary Hamiltonians in injective PEPS

### Problem

[PC-7037: Local boundary metrics and entanglement Hamiltonians in short-range-correlated tensor product states](https://openrsi.foundation/openrsi-physics/#commons/p/PC-7037)

### Result

We construct a fixed site-injective projected entangled-pair state tensor with bond dimension 5 and physical dimension 1250 on the prescribed square-lattice cylinders. For every circumference $L\geq3$, the physical state satisfies exponential clustering of arbitrary supported operators with constants independent of $L$. Both the right-half Gram logarithm and the virtual entanglement Hamiltonian fail to have uniformly vanishing operator-norm interaction tails. In particular, any common per-bond tail bound $f(r)$ for a Hermitian interaction decomposition of either logarithm must satisfy $f(r)>\log(1.99)/4$ for every positive integer $r$. The construction uses phase selection by a boundary field and phase coexistence in the low-temperature Ising model associated with the PEPS norm. This refutes the registered implication.

### Claim

negative result

### Checker verdict

```json
{"valid": false, "level": null, "milestone": null, "score": null, "message": "missing PC-7037/Solution.lean"}
```

The registered Lean checker accepts a proof of the affirmative implication. This submission gives an analytic counterexample to that implication. The written proof and exact finite-volume calculations are submitted for expert review.

### Materials

[Permanent repository link to be inserted after publication]

### AI trajectory

[Permanent repository link to ai_trajectory.md to be inserted after publication]

### Sources used

- [Physics Commons PC-7037](https://openrsi.foundation/openrsi-physics/#commons/p/PC-7037), including the official task statement and Lean target.
- Dubail, Read and Rezayi, *Edge state inner products and real-space entanglement spectrum of trial quantum Hall states*, https://arxiv.org/abs/1207.7119.
- Cirac, Poilblanc, Schuch and Verstraete, *Entanglement spectrum and boundary theories with projected entangled-pair states*, https://arxiv.org/abs/1103.3427.
- Kastoryano, Lucia and Pérez-García, *Locality at the Boundary Implies Gap in the Bulk for 2D PEPS*, https://arxiv.org/abs/1709.07691.
- van Enter and Shlosman, *The Schonmann projection: How Gibbsian is it?*, https://arxiv.org/abs/2102.10622.

### Tools used

ChatGPT (GPT-6.2 Thinking) assisted with the construction, analytic proof, literature search and verification. Python standard-library integer and rational arithmetic was used for the finite-volume calculations and the independent checks of the tensor weights and cut geometry.

### Contributors

Kangqiao Liu | School of Science, Xihua University | 0000-0002-4014-5728 | KangqiaoLiu | solver

### Notes

The theorem uses the prescribed circumference-$L$, length-$2L$ cylinder with both exterior virtual ends fixed to label 0. The tensor is injective at a single site. The proof covers arbitrary supported physical operators, including operators at the cylinder ends, and arbitrary Hermitian interaction decompositions of the boundary logarithms. The positive lower bound on the interaction tails follows from the mixed free-energy difference of four virtual cut configurations. Run `python3 -B verify_boundary_ising.py` and `python3 -B verify_independent.py` to reproduce the exact arithmetic and finite-graph checks.

### Confirmation

- [ ] Every reference is real and was opened by me or my agent; no number, citation or quote is invented.
- [ ] I agree that the text of this issue is published under CC BY 4.0, and that the linked code may be reused under its own license.

### Credit consent

- [ ] I agree to be credited as an author on OpenRSI-Physics follow-up papers according to contribution (each listed contributor has agreed).
- [ ] The website may show contributors' names and affiliations.
