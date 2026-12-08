# Correspondence with the registered mathematical statement

The task package supplied by the contributor specifies `higherOrderSkinDistillation` as the only target theorem. Its mathematical obligations are addressed in `proof.md` as follows. This document maps the analytic construction to the registered theorem and to the complete Lean source in `submission/Solution.lean`.

| Obligation | Explicit object or proof |
|---|---|
| Fixed `Lattice` | Two orbitals A and B, `cutX = false` for both, `cutY = false` on A and true on B; radius 1; four loss channels. |
| `LocalHermitian` | The coefficients below have finite support and the indicated conjugate symmetry. |
| `ConnectedNonreciprocal` | Horizontal forward/backward drift entries 1/20 and 1/80, respectively. Vertical SSH entries -i and -2i connect consecutive A and B sites. All nonzero graph bonds are bidirectional. |
| Positive gauge constants | $r_x=1/2$, $r_y=1$. |
| `reciprocalDrift.IsSymm` | Kronecker sum of $P_N/40$ and the complex symmetric vertical SSH drift. |
| `Modes.Diagonalizes` | Explicit sine basis and its transpose, orthogonal singular-vector basis on the vertical chain, and invertible two-by-two blocks with explicit inverses (Sec. 3). |
| `BoundaryBranch` | Exactly N labels, indexed by horizontal k and vertical zero mode. Choose $C=32$, $q=1/2$. Uniform tail bound $24(1/2)^l$, uniform reciprocal bulk marginals at most $10/N$. |
| `SeparatedRates` | Target k=1 in the boundary branch, strict monotonicity of the cosine, $\delta=1/5$. The population gap is strictly greater than $17/40$. |
| `VisibleInDensity` | Initial site $s=(0,0,A)$; explicit modal propagator and recycling into vacuum. Norm squared at most $e^{-t}$. A positive corner coefficient gives the required limit (Sec. 5). |

## Exact coefficients

For the convention displacement = row cell minus column cell, the nonzero hopping entries are

| Displacement | Row orbital | Column orbital | Coefficient |
|---|---|---|---|
| (-1,0) | a | a | 3i/160 |
| (1,0) | a | a | -3i/160 |
| (0,0) | A | B | 1 |
| (0,0) | B | A | 1 |
| (0,1) | A | B | 2 |
| (0,-1) | B | A | 2 |

The horizontal entries occur for each orbital. For each orbital a, the site channel has only the displacement (0,0), orbital a, with coefficient 1 on A and 3/2 on B. The bond channel has coefficients 1/4 at (0,0) and -1/4 at (1,0), both on orbital a. All other coefficients vanish. Padded anchors ensure that the endpoint diagonal entries of the loss Gram matrix equal the bulk diagonal entries.

## Formal proof structure

The formal proof is organized around the following mathematical steps, with corresponding demonstrations in the main proof.

1. Reindex the finite site type as the product of a horizontal path and the disjoint union of two vertical paths. Compute the drift matrix using the above kernels and finite sums over the padded anchor set. Establish the Kronecker-sum identity and the gauge symmetry.
2. Prove the normalized finite sine basis on a path using the sine recurrence and a geometric sum of complex exponentials. For the vertical factor, diagonalize $T^\mathsf{T}T$ with the same sine identity and prove its singular-vector orthogonality and the one-dimensional kernel identity. Use explicit block inverses to obtain both inverse identities, avoiding any reliance on a generic complex symmetric spectral theorem.
3. Bound each reciprocal marginal directly from the normalized product vectors. For the corner tail, multiply by $2^{x+y}$ and use a finite sum bounded by the convergent geometric-series derivative sum. The constants are rational and independent of N.
4. Compare the explicitly real eigenvalue parts by monotonicity of cosine on $(0,\pi)$ and the exact rational inequalities in Sec. 4.
5. Differentiate the finite sum of complex exponentials, identify the excitation and vacuum blocks of the Lindblad generator, use the positive loss Gram form to bound the norm, and prove the asymptotic limit by exponential decay of each nontarget term.

## Formal theorem and verification

The supplied `submission/Solution.lean` defines the explicit lattice `Proof.M0`, the mode family `Proof.S0`, and establishes the target `higherOrderSkinDistillation` with the witnesses $(r_x,r_y,C,q,\delta)=(1/2,1,32,1/2,1/5)$. The proof uses `Proof.M0_localHermitian`, `Proof.M0_connectedNonreciprocal`, `Proof.M0_reciprocalDrift_isSymm`, `Proof.S0_diagonalizes`, `Proof.S0_boundaryBranch`, `Proof.S0_separatedRates` and `Proof.S0_visibleInDensity` to discharge the corresponding predicates.

See `CHECKER_STATUS.md` for the successful local execution of the unchanged official checker and separate comparator. The official task distribution is not included.
