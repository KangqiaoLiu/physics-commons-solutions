# PC-7037: Exponential clustering does not imply locality of boundary Hamiltonians in injective PEPS

This result gives an explicit counterexample to the implication from uniform exponential clustering of physical observables to uniform locality of the virtual boundary logarithms on growing cylinders. A fixed site-injective projected entangled-pair state (PEPS) tensor of bond dimension 5 and physical dimension 1250 encodes a low-temperature Ising model in its squared amplitudes. The field at one end selects the positive-magnetization phase on the complete cylinder. A particular cut configuration leaves the right half at zero field, allowing phase coexistence. The resulting mixed free-energy difference stays larger than log(1.99) at arbitrary separation. It forces a strictly positive lower bound on the per-bond operator-norm interaction tails of both the right Gram logarithm and the virtual entanglement Hamiltonian.

## Mathematical result

The theorem in `proof.md` specifies the tensor, geometry, boundary conditions, clustering inequality, and uniform locality condition. It proves the result for every circumference L >= 3, with explicit size-independent constants. It includes a finite-volume percolation estimate, a two-replica argument for classical correlations, and the reduction of arbitrary supported quantum observables to bounded classical functions. The final part derives the obstruction for every Hermitian interaction decomposition.

## Reproduction

The verification programs require Python 3.10 or later and use only the standard library. From this directory, run:

```sh
python3 -B verify_boundary_ising.py
python3 -B verify_independent.py
```

The first program computes the boundary partition functions by exact integer transfer matrices for circumferences 3 through 7, and verifies the rational inequalities used in the proof. The second derives the edge weights from the tensor, independently enumerates all 512 spin configurations for circumference 3, and checks the cut geometry on small cylinders and selected connected subsets of larger cylinders. The corresponding outputs are in `verification_output.txt`, `verify_boundary_ising.json`, and `independent_output.txt`.

The finite computations accompany the analytic theorem, which establishes the inequalities uniformly in system size.

## Review and submission

The registered Lean theorem asks for the affirmative implication. The result here is its negation, with a written mathematical proof. The official checker's output is recorded in `check_output.txt`; the mathematical result is intended for expert review. The proposed submission text is in `submission_draft.md`. Reproduction details and the available research-session excerpts are in `log.md` and `ai_trajectory.md`.
